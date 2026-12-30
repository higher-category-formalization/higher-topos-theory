module

public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
public import HigherToposTheory.Chapter5.YonedaColimitGeneration
public import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.DiagramDecompositionExtension
import HigherToposTheory.Chapter4.FullKappaSmallColimitPreservation
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter4.SmallSubcomplexColimitAssembly
import HigherToposTheory.Chapter5.CompactFilteredLifts
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.PresheafEquivalenceCriterion
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter6.FiniteLimitStableSubcategories
import HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter5.ColimitPreservationOnCompacts

/-!
# Filtered colimits of a small family of compact objects

Let `g : B ⟶ C` be a functor. `kappaFilteredColimitObjects g κ` is the class of the objects of `C`
which are colimits of small `κ`-filtered diagrams `K ⟶ B ⟶ C`. If `g` is fully faithful with values
in the `κ`-compact objects, then this class is the essential image of the functor `Ind_κ(B) ⟶ C` of
[HTT Propositions 5.3.5.10 and 5.3.5.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=424).

* `isStableUnderSmallColimits_kappaFilteredColimitObjects`: let `C` have small colimits, and let
  the essential image of `g` contain the colimits of all `κ`-small diagrams of its objects. Then
  the class is stable under small colimits in `C`.
* `kappaFilteredColimitObjects_colimitConeApex`: under the same hypothesis on `g`, the colimit of
  *every* small diagram `K ⟶ B ⟶ C` belongs to the class. The diagram is decomposed into the
  colimits over the `κ`-small simplicial subsets of `K` ([HTT Corollary
  4.2.3.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=271)).

The first statement does not use `Ind_κ(B)`. The functor `B ⟶ C` extends to a functor from the
presheaves on `B` to `C` which preserves small colimits, and the class is the essential image of
the restriction of this functor to a full subcategory, on which it is fully faithful; a small
diagram in the class lifts to presheaves, and the colimit of the lift is a small colimit of objects
of `B`.
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits)
open LeanFormalizations.Quasicategories (IsKappaSmall)
open scoped CategoryTheory.Prod Simplicial

universe u v w s

namespace HigherToposTheory

noncomputable section

/-- The objects of `C` which are colimits of small `κ`-filtered diagrams of the form `d ≫ g`. -/
@[expose] def kappaFilteredColimitObjects {B C : SSet.{v}} (g : B ⟶ C) (κ : Cardinal.{w}) :
    ObjectProperty C.HomotopyCategory := fun x ↦
  ∃ (K : SSet.{v}) (_ : FunctorToTypes.Small.{u} K) (_ : IsKappaFiltered K κ) (d : K ⟶ B)
    (c : simplicialRightCone K ⟶ C), simplicialRightConeDiagram.app K ≫ c = d ≫ g ∧
      IsColimitDiagram c ∧ Nonempty (HomotopyCategory.mk (colimitConeApex c) ≅ x)

section

variable {B C : SSet.{v}} {g : B ⟶ C} {κ : Cardinal.{w}}

/-- Objects isomorphic to a `κ`-filtered colimit of values of `g` are such colimits. -/
theorem kappaFilteredColimitObjects_of_iso {x y : C.HomotopyCategory} (e : x ≅ y)
    (hx : kappaFilteredColimitObjects.{u} g κ x) : kappaFilteredColimitObjects.{u} g κ y := by
  obtain ⟨K, hK, hKκ, d, c, h, hc, ⟨i⟩⟩ := hx
  exact ⟨K, hK, hKκ, d, c, h, hc, ⟨i ≪≫ e⟩⟩

/-- The values of `g` are `κ`-filtered colimits of values of `g`. -/
theorem kappaFilteredColimitObjects_apply [C.Quasicategory] (hκ : κ.IsRegular) (b : B _⦋0⦌) :
    kappaFilteredColimitObjects.{u} g κ (HomotopyCategory.mk (g.app (op ⦋0⦌) b)) :=
  ⟨Δ[1], fun _ ↦ inferInstance,
    (isKappaFiltered_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isKappaFiltered_stdSimplexOne hκ),
    SSet.const b,
    SSet.const (g.app (op ⦋0⦌) b), (SSet.comp_const _ _).trans (SSet.const_comp _ _).symm,
    isColimitDiagram_const_of_isWeaklyContractible (isWeaklyContractible_stdSimplex ⦋1⦌) _,
    ⟨eqToIso (congrArg HomotopyCategory.mk ((SSet.yonedaEquiv_comp
      (simplicialJoinInr _ Δ[0]) _).trans (constMap_app_vertex _ _)))⟩⟩

/-- A diagram whose vertices lie in the essential image of a fully faithful functor lifts along
this functor up to homotopy. -/
theorem exists_areHomotopic_comp_of_essentialImage [B.Quasicategory] [C.Quasicategory]
    (hg : SimplicialMap.IsFullyFaithful g) {K : SSet.{v}} (p : K ⟶ C)
    (hp : ∀ k : K _⦋0⦌, essentialImageProperty g (HomotopyCategory.mk (p.app (op ⦋0⦌) k))) :
    ∃ d : K ⟶ B, AreHomotopic (d ≫ g) p := by
  have : (essentialImageSubcategory g : SSet.{v}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨r, -, hr⟩ := (categoricalEquivalences_iff_exists_inverse _).1
    (categoricalEquivalences_toEssentialImage hg)
  let q : K ⟶ (essentialImageSubcategory g : SSet.{v}) :=
    Subcomplex.lift p (range_le_fullSubcategory_of_vertices _ _ hp)
  have hq : q ≫ (essentialImageSubcategory g).ι = p := Subcomplex.lift_ι _ _
  have h := (((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hr).comp_left q).comp_right
    (essentialImageSubcategory g).ι
  refine ⟨q ≫ r, ?_⟩
  rw [Category.comp_id, hq] at h
  simpa only [Category.assoc, toEssentialImage_ι] using h

/-- A `κ`-filtered colimit of objects in the essential image of `g`. -/
theorem kappaFilteredColimitObjects_colimitConeApex_of_essentialImage
    [B.Quasicategory] [C.Quasicategory]
    (hC : AdmitsSmallColimits.{u} C) (hg : SimplicialMap.IsFullyFaithful g) {K : SSet.{v}}
    [hK : FunctorToTypes.Small.{u} K] (hKκ : IsKappaFiltered K κ) (c : simplicialRightCone K ⟶ C)
    (hc : IsColimitDiagram c) (hk : ∀ k : K _⦋0⦌, essentialImageProperty g (HomotopyCategory.mk
      ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k))) :
    kappaFilteredColimitObjects.{u} g κ (HomotopyCategory.mk (colimitConeApex c)) := by
  obtain ⟨d, hd⟩ := exists_areHomotopic_comp_of_essentialImage hg _ hk
  obtain ⟨c', hb, hc'⟩ := hC (d ≫ g)
  exact ⟨K, hK, hKκ, d, c', hb, hc',
    (areHomotopic_cones_of_base hc' hc (hb ▸ hd)).nonempty_iso_app (simplicialRightConeVertex K)⟩

open DiagramDecomposition in
set_option backward.isDefEq.respectTransparency false in
/-- Suppose that the essential image of `g` contains the colimits of all `κ`-small diagrams of its
objects. Then the colimit of every small diagram `p ≫ g` is a `κ`-filtered colimit of values
of `g`. -/
theorem kappaFilteredColimitObjects_colimitConeApex
    [B.Quasicategory] [C.Quasicategory] (hC : AdmitsSmallColimits.{u} C) (hκ : κ.IsRegular)
    (hg : SimplicialMap.IsFullyFaithful g)
    (hsmall : ∀ ⦃V : SSet.{v}⦄, IsKappaSmall V κ → ∀ c : simplicialRightCone V ⟶ C,
      IsColimitDiagram c → (∀ k : V _⦋0⦌, essentialImageProperty g (HomotopyCategory.mk
        ((simplicialRightConeDiagram.app V ≫ c).app (op ⦋0⦌) k))) →
      essentialImageProperty g (HomotopyCategory.mk (colimitConeApex c)))
    {K : SSet.{v}} [FunctorToTypes.Small.{u} K] (p : K ⟶ B) (c : simplicialRightCone K ⟶ C)
    (hbase : simplicialRightConeDiagram.app K ≫ c = p ≫ g) (hc : IsColimitDiagram c) :
    kappaFilteredColimitObjects.{u} g κ (HomotopyCategory.mk (colimitConeApex c)) := by
  let T := subcomplexDiagram (smallSubcomplexFamily K κ)
  have hstage (V : SmallSubcomplex K κ) : ∃ q : simplicialRightCone V.val.toSSet ⟶ C,
      simplicialRightConeDiagram.app V.val.toSSet ≫ q =
        V.val.ι ≫ simplicialRightConeDiagram.app K ≫ c ∧ IsColimitDiagram q ∧
      essentialImageProperty g (HomotopyCategory.mk (colimitConeApex q)) := by
    have : FunctorToTypes.Small.{u} V.val.toSSet := fun d ↦
      small_of_injective (f := (Subtype.val : V.val.obj d → K.obj d)) Subtype.val_injective
    obtain ⟨q, hq, hqc⟩ := hC (V.val.ι ≫ simplicialRightConeDiagram.app K ≫ c)
    refine ⟨q, hq, hqc, hsmall V.property q hqc fun k ↦ ?_⟩
    rw [hq, hbase]
    exact ⟨HomotopyCategory.mk ((V.val.ι ≫ p).app (op ⦋0⦌) k), ⟨Iso.refl _⟩⟩
  choose q hq hqc hqg using hstage
  obtain ⟨r, hr, hcones⟩ := exists_decomposition_extension T
    (simplicialRightConeDiagram.app K ≫ c) q hq hqc
  have hrc (V : SmallSubcomplex K κ) : IsColimitDiagram (coneMap T V ≫ r) :=
    (hcones V).symm ▸ hqc V
  obtain ⟨b, hb, hbc⟩ := exists_cone_over_prefix T r hrc c hr
  obtain ⟨h₀, h₁⟩ := smallSubcomplexFamily_simplexLiftConditions K hκ
  have hn := isRightAnodyne_nerveInclusion T h₀ h₁
  have hbn := (isColimitDiagram_prefix_iff_nerve T r hrc hn b hb).1 (hbc.symm ▸ hc)
  have := small_nerve_smallSubcomplex.{u} K κ
  have hbase' : simplicialRightConeDiagram.app _ ≫
      simplicialRightConeFunctor.map (nerveInclusion T) ≫ b = nerveInclusion T ≫ r := by
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Functor.id_map,
      Category.assoc, hb]
  have key := kappaFilteredColimitObjects_colimitConeApex_of_essentialImage hC hg
    (SmallSubcomplex.isKappaFiltered_nerve hκ) _ hbn fun k ↦ by
      rw [hbase']
      obtain ⟨V, rfl⟩ := nerveEquiv.symm.surjective k
      have h : (nerveInclusion T ≫ r).app (op ⦋0⦌) (nerveEquiv.symm V) =
          colimitConeApex (q V) := by
        rw [← hcones V]
        exact congrArg (r.app (op ⦋0⦌)) (coneMap_vertex T V).symm
      exact (congrArg (fun z ↦ essentialImageProperty g (HomotopyCategory.mk z)) h).mpr (hqg V)
  have hv {L M : SSet.{v}} (i : L ⟶ M) (e : simplicialRightCone M ⟶ C) :
      colimitConeApex (simplicialRightConeFunctor.map i ≫ e) = colimitConeApex e := by
    have hp : simplicialRightConePoint.app L ≫ simplicialRightConeFunctor.map i =
        simplicialRightConePoint.app M :=
      (simplicialJoinInr_naturality i (𝟙 (Δ[0] : SSet.{v}))).trans (Category.id_comp _)
    exact congrArg (fun t : (Δ[0] : SSet.{v}) ⟶ _ ↦ SSet.yonedaEquiv (t ≫ e)) hp
  rwa [hv, ← hv (prefixInclusion T), hbc] at key

end

/-- A colimit cone `q ≫ R` is homotopic to every colimit cone with a homotopic base. -/
private theorem areHomotopic_comp_of_base {J C D : SSet.{v}} [C.Quasicategory]
    {q : simplicialRightCone J ⟶ D} {R : D ⟶ C} {c : simplicialRightCone J ⟶ C} {p : J ⟶ D}
    (hqR : IsColimitDiagram (q ≫ R)) (hc : IsColimitDiagram c)
    (hq : simplicialRightConeDiagram.app J ≫ q = p)
    (h : AreHomotopic (p ≫ R) (simplicialRightConeDiagram.app J ≫ c)) :
    AreHomotopic (q ≫ R) c := by
  subst hq
  exact areHomotopic_cones_of_base hqR hc h

/-- Every presheaf is the colimit of a small diagram of representable presheaves. -/
private theorem exists_yonedaColimitDiagram (A : SSet.{u})
    (Y : (PresheafAmbient.presheaves.{u, w} A) _⦋0⦌) :
    ∃ (J : SSet.{max (u + 1) w}) (_ : FunctorToTypes.Small.{u} J)
      (π : J ⟶ PresheafAmbient.ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A))
      (q : simplicialRightCone J ⟶ PresheafAmbient.presheaves.{u, w} A),
      simplicialRightConeDiagram.app J ≫ q = π ≫ PresheafAmbient.yoneda.{u, w} A ∧
        IsColimitDiagram q ∧ colimitConeApex q = Y :=
  ⟨PresheafAmbient.densityIndex.{u, w} A Y, PresheafAmbient.densityIndex_small.{u, w} A Y,
    PointwiseKanExtension.linkProjection _ _, PresheafAmbient.densityCone.{u, w} A Y,
    PointwiseKanExtension.linkEvaluation_inl .., PresheafAmbient.isColimitDiagram_densityCone A Y,
    (congrArg SSet.yonedaEquiv (PointwiseKanExtension.linkEvaluation_inr ..)).trans
      (SSet.yonedaEquiv_const _)⟩

/-- **Closure under small colimits.** Let `C` have small colimits, let `g : B ⟶ C` be a fully
faithful functor from a small ∞-category with values in the `κ`-compact objects, and suppose that
its essential image contains the colimits of all `κ`-small diagrams of its objects. Then the
`κ`-filtered colimits of values of `g` are stable under small colimits.

The proof replaces `C` by presheaves on a small model of `B`: the colimit-preserving extension of
`g` is fully faithful on the relevant presheaves, a small diagram therefore lifts, and the colimit
of the lift is the colimit of its small density diagram of representable presheaves. -/
theorem isStableUnderSmallColimits_kappaFilteredColimitObjects {B C : SSet.{max (u + 1) w}}
    [B.Quasicategory] [FunctorToTypes.Small.{u} B] [C.Quasicategory] {κ : Cardinal.{s}}
    {g : B ⟶ C} (hC : AdmitsSmallColimits.{u} C) (hκ : κ.IsRegular)
    (hg : SimplicialMap.IsFullyFaithful g)
    (hcompact : ∀ b, IsKappaCompactObject.{max (u + 1) w, s, u} κ (g.app (op ⦋0⦌) b))
    (hsmall : ∀ ⦃V : SSet.{max (u + 1) w}⦄, IsKappaSmall V κ →
      ∀ c : simplicialRightCone V ⟶ C, IsColimitDiagram c →
        (∀ k : V _⦋0⦌, essentialImageProperty g (HomotopyCategory.mk
          ((simplicialRightConeDiagram.app V ≫ c).app (op ⦋0⦌) k))) →
        essentialImageProperty g (HomotopyCategory.mk (colimitConeApex c))) :
    IsStableUnderSmallColimits.{u} (kappaFilteredColimitObjects.{u} g κ) := by
  obtain ⟨A, _, ⟨e⟩⟩ := exists_smallModel_quasicategory.{u, w} B
  have := quasicategory_lifted.{u, w} A
  obtain ⟨R, hR', hRg⟩ := (isFreeCocompletion_yoneda.{u, w} A).exists_extension
    (D := C) (fun {K} hK d ↦ @hC K hK d) (g := e.hom ≫ g)
    (fun _ _ h ↦ (Set.notMem_empty _ h).elim)
  have hR : PreservesSmallColimits.{u} R := fun {K} hK ↦ hR' hK
  have hff : SimplicialMap.IsFullyFaithful (PresheafAmbient.yoneda.{u, w} A ≫ R) :=
    isFullyFaithful_of_areHomotopic hRg.symm (isFullyFaithful_comp_iso e hg)
  have hRc (a) : IsKappaCompactObject.{max (u + 1) w, s, u} κ
      ((PresheafAmbient.yoneda.{u, w} A ≫ R).app (op ⦋0⦌) a) := by
    obtain ⟨i⟩ := hRg.nonempty_iso_app a
    exact (hcompact _).of_iso i.symm
  -- The values of `R` are `κ`-filtered colimits of values of `g`.
  have hRmem (Y : (PresheafAmbient.presheaves.{u, w} A) _⦋0⦌) :
      kappaFilteredColimitObjects.{u} g κ (HomotopyCategory.mk (R.app (op ⦋0⦌) Y)) := by
    obtain ⟨J, _, π, q, hq, hqc, rfl⟩ := exists_yonedaColimitDiagram.{u, w} A Y
    obtain ⟨c, hcb, hc⟩ := hC ((π ≫ e.hom) ≫ g)
    obtain ⟨i⟩ := (areHomotopic_comp_of_base (hR q hqc) hc hq (by
      rw [hcb]
      simpa only [Category.assoc] using hRg.comp_left π)).symm.nonempty_iso_app
        (simplicialRightConeVertex _)
    exact kappaFilteredColimitObjects_of_iso i
      (kappaFilteredColimitObjects_colimitConeApex hC hκ hg hsmall (π ≫ e.hom) c hcb hc)
  rw [isStableUnderSmallColimits_iff]
  intro K hK c hc hk
  let P := mappingEquivalenceObjects R
  have : (fullSubcategory _ P : SSet.{max (u + 1) w}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hP := isFullyFaithful_mappingEquivalenceObjects @hR
  -- The diagram lifts to presheaves up to homotopy.
  obtain ⟨d, hd⟩ := exists_areHomotopic_comp_of_essentialImage hP _ fun k ↦ by
    obtain ⟨J, _, hJ, d, c, hbase, hc, ⟨i⟩⟩ := hk k
    obtain ⟨q, hq, hqc⟩ := admitsSmallColimits_presheaves.{u, w} A
      ((d ≫ e.inv) ≫ PresheafAmbient.yoneda.{u, w} A)
    let z : (fullSubcategory _ P : SSet.{max (u + 1) w}) _⦋0⦌ := ⟨colimitConeApex q,
      (mem_fullSubcategory_obj_zero _ _).2
        (mappingEquivalenceObjects_colimitConeApex @hR hff hRc hJ _ q hqc hq)⟩
    have h : AreHomotopic (q ≫ R) c := areHomotopic_cones_of_base (hR q hqc) hc (by
      rw [← Category.assoc, hq, hbase, Category.assoc]
      have h := hRg.comp_left (d ≫ e.inv)
      rwa [Category.assoc d e.inv (e.hom ≫ g), e.inv_hom_id_assoc] at h)
    obtain ⟨j⟩ := h.nonempty_iso_app (simplicialRightConeVertex J)
    exact ⟨HomotopyCategory.mk z, ⟨j ≪≫ i⟩⟩
  obtain ⟨q, hq, hqc⟩ := admitsSmallColimits_presheaves.{u, w} A (d ≫ (fullSubcategory _ P).ι)
  obtain ⟨i⟩ := (areHomotopic_comp_of_base (hR q hqc) hc hq (by
    rw [Category.assoc]
    exact hd)).nonempty_iso_app (simplicialRightConeVertex K)
  exact kappaFilteredColimitObjects_of_iso i (hRmem (colimitConeApex q))

end

end HigherToposTheory
