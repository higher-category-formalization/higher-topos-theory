module

public import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
public import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter4.DiagramDecompositionExtension
import HigherToposTheory.Chapter4.FullKappaSmallColimitPreservation
import HigherToposTheory.Chapter4.SmallSubcomplexColimitAssembly
import HigherToposTheory.Chapter4.SmallSubcomplexColimitPreservation
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.PresheafEquivalenceCriterion
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter5.PresheafSlices
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import all HigherToposTheory.Chapter5.CompletelyCompactPresheaves
import all HigherToposTheory.Chapter5.ContinuousFunctorLimits
import all HigherToposTheory.Chapter5.FullyFaithfulPresheafFunctors
import all HigherToposTheory.Chapter5.KappaCompactLeftFibrations
import all HigherToposTheory.Chapter5.PrintedPresheafEvaluation

/-!
# Preservation of colimits by functors out of κ-accessible ∞-categories

**HTT Proposition 5.5.1.9** (April 9, 2017). Let `C` be a presentable `κ`-accessible ∞-category. A
functor `f : C ⟶ D` preserves small colimits if and only if it preserves small `κ`-filtered colimits
and its restriction to the full subcategory of `κ`-compact objects preserves `κ`-small colimits. The
second condition refers to colimits formed among the `κ`-compact objects; we show that they exist,
and that they are the colimits formed in `C` (**HTT Corollary 5.3.4.15**).

Presentable and `κ`-accessible are taken with accessibility in the form of HTT Proposition
5.4.2.2(3) (`IsKappaAccessibleQuasicategory`). For `C : SSet.{u + 1}` this agrees with
Definition 5.4.2.1, by `isIndKappaAccessible_iff` in `Chapter6/LiteralAccessibility`.

The printed proof extends `f` from the compact generators to all presheaves and compares the
extension with `f` along a localization. We argue without a localization functor. A small-colimit
preserving functor `R` from presheaves on a small ∞-category of compact generators to `C` restricts
to an equivalence from a full subcategory. The composite `R ≫ f` is a left Kan extension of its
restriction to the representable presheaves: a small diagram of generators is the union of its
`κ`-small subdiagrams, whose colimits `f` preserves by the second condition, and these colimits form
a `κ`-filtered diagram, whose colimit `f` preserves by the first. So `R ≫ f` preserves small
colimits. Every small diagram in `C` lifts to presheaves up to homotopy, and the claim follows. This
uses neither colimits in `D` nor local smallness of `C` or `D`.

The reduction to `κ`-small subdiagrams, the passage to a left Kan extension and the lifting of
diagrams are adapted from the private lemma `preservesSmallColimits_of_indYonedaStages` and its
auxiliary lemmas in the draft pull requests #1405 and #1406 by ochachacha, which treat functors out
of an ∞-category of Ind-objects.
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits)
open LeanFormalizations.Quasicategories (PreservesKappaSmallColimits IsKappaSmall)
open scoped CategoryTheory.Prod Simplicial

universe u v w s

namespace HigherToposTheory

noncomputable section

/-! ### Cones with homotopic bases -/

/-- Colimit cones with homotopic bases are homotopic. -/
private theorem areHomotopic_cones_of_base {K X : SSet.{v}} [X.Quasicategory]
    {a b : simplicialRightCone K ⟶ X} (ha : IsColimitDiagram a) (hb : IsColimitDiagram b)
    (h : AreHomotopic (simplicialRightConeDiagram.app K ≫ a)
      (simplicialRightConeDiagram.app K ≫ b)) : AreHomotopic a b := by
  have : Mono (simplicialRightConeDiagram.app K) :=
    LeanFormalizations.Quasicategories.mono_inl _ _
  obtain ⟨a', ha', haa⟩ := exists_homotopic_extension_of_base (simplicialRightConeDiagram.app K) a h
  exact haa.trans (areHomotopic_of_isColimitDiagram_same_base
    ((isColimitDiagram_iff_of_areHomotopic haa).1 ha) hb ha')

/-! ### Decomposition into κ-small subdiagrams -/

private theorem small_subcomplex (K : SSet.{v}) [FunctorToTypes.Small.{u} K] :
    Small.{u} K.Subcomplex := by
  have (n : ℕ) : Small.{u} (K _⦋n⦌) := ‹FunctorToTypes.Small.{u} K› _
  refine small_of_injective (f := fun (A : K.Subcomplex) (n : ℕ) ↦ A.obj (op ⦋n⦌)) fun A B h ↦ ?_
  apply Subfunctor.ext
  funext ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n => exact congrFun h n

private theorem small_nerve_smallSubcomplex (K : SSet.{v}) [FunctorToTypes.Small.{u} K]
    (κ : Cardinal.{w}) : FunctorToTypes.Small.{u} (nerve (SmallSubcomplex K κ)) := by
  have := small_subcomplex.{u} K
  have : Small.{u} (SmallSubcomplex K κ) := small_of_injective Subtype.val_injective
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    change Small.{u} (ComposableArrows (SmallSubcomplex K κ) n)
    refine small_of_injective (f := fun (x : ComposableArrows (SmallSubcomplex K κ) n)
      (i : Fin (n + 1)) ↦ x.obj i) fun x y h ↦ ?_
    exact ComposableArrows.ext (fun i ↦ congrFun h i) (by subsingleton)

open DiagramDecomposition in
set_option backward.isDefEq.respectTransparency false in
/-- Let `f` preserve small `κ`-filtered colimits. A small colimit cone is preserved by `f` if every
`κ`-small subdiagram has a colimit which is preserved by `f`. -/
private theorem isColimitDiagram_comp_of_smallSubcomplexes {C D K : SSet.{v}} [C.Quasicategory]
    [D.Quasicategory] [FunctorToTypes.Small.{u} K] {κ : Cardinal.{w}} (hκ : κ.IsRegular)
    {f : C ⟶ D}
    (hf : ∀ {J : SSet.{v}} [FunctorToTypes.Small.{u} J], IsKappaFiltered J κ →
      ∀ c : simplicialRightCone J ⟶ C, IsColimitDiagram c → IsColimitDiagram (c ≫ f))
    (c : simplicialRightCone K ⟶ C) (hc : IsColimitDiagram c)
    (hstage : ∀ V : SmallSubcomplex K κ, ∃ q : simplicialRightCone V.val.toSSet ⟶ C,
      simplicialRightConeDiagram.app V.val.toSSet ≫ q =
        V.val.ι ≫ simplicialRightConeDiagram.app K ≫ c ∧
      IsColimitDiagram q ∧ IsColimitDiagram (q ≫ f)) :
    IsColimitDiagram (c ≫ f) := by
  let T := subcomplexDiagram (smallSubcomplexFamily K κ)
  let p := simplicialRightConeDiagram.app K ≫ c
  choose q hq hqc hqf using hstage
  obtain ⟨r, hr, hcones⟩ := exists_decomposition_extension T p q hq hqc
  have hrc (V : SmallSubcomplex K κ) : IsColimitDiagram (coneMap T V ≫ r) :=
    (hcones V).symm ▸ hqc V
  have hrf (V : SmallSubcomplex K κ) : IsColimitDiagram (coneMap T V ≫ r ≫ f) := by
    rw [← Category.assoc, hcones V]
    exact hqf V
  obtain ⟨b, hb, hbc⟩ := exists_cone_over_prefix T r hrc c hr
  obtain ⟨h₀, h₁⟩ := smallSubcomplexFamily_simplexLiftConditions K hκ
  have hn := isRightAnodyne_nerveInclusion T h₀ h₁
  have hbn := (isColimitDiagram_prefix_iff_nerve T r hrc hn b hb).1 (hbc.symm ▸ hc)
  have := small_nerve_smallSubcomplex.{u} K κ
  have himage := hf (SmallSubcomplex.isKappaFiltered_nerve hκ) _ hbn
  rw [Category.assoc] at himage
  have h := (isColimitDiagram_prefix_iff_nerve T (r ≫ f) hrf hn (b ≫ f)
    (by rw [← Category.assoc, hb])).2 himage
  rwa [← Category.assoc, hbc] at h

/-! ### Presentation as a full subcategory of presheaves -/

section Presentation

private theorem isFullyFaithful_comp_iso {X Y Z : SSet.{v}} (e : X ≅ Y) {g : Y ⟶ Z}
    (hg : SimplicialMap.IsFullyFaithful g) : SimplicialMap.IsFullyFaithful (e.hom ≫ g) :=
  (SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory _).2 fun x y ↦
    (isIso_homotopyHomMap_comp_iff e.hom g ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom)).1 x y).2
        ((SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory _).1 hg _ _)

local notation "W" => simplicialGeometricWeakEquivalences

/-- Compactness of `x`, tested on the family of arrows with source `x`. -/
private theorem geometric_fixedSource_of_isKappaCompactObject {C K : SSet.{v}} [C.Quasicategory]
    {κ : Cardinal.{w}} {x : C _⦋0⦌} (hx : IsKappaCompactObject.{v, w, u} κ x)
    [FunctorToTypes.Small.{u} K] (hK : IsKappaFiltered K κ) (c : simplicialRightCone K ⟶ C)
    (hc : IsColimitDiagram c) :
    W (pullback.fst (pullback.snd
      (LeanFormalizations.Quasicategories.fixedSourceArrowsTarget x) c)
        (simplicialRightConeDiagram.app K)) := by
  have h := (zigzag_pullback c (fixedSource_zigzag_pointUnder x)).geometric_restriction_iff
    (simplicialRightConeDiagram.app K)
  rw [Over.mapPullbackAdj_counit_app, Over.mapPullbackAdj_counit_app] at h
  exact h.2 (((isKappaCompactObject_iff_geometric x).1 hx).2 hK c hc)

/-- A small simplicial set in a common ambient universe. -/
private abbrev ambientModel (A : SSet.{u}) : SSet.{max (u + 1) w} :=
  PresheafAmbient.ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A)

variable {A : SSet.{u}} {C : SSet.{max (u + 1) w}}

/-- The presheaves `Y` such that `R` induces equivalences on the mapping spaces from the
representable presheaves to `Y`. -/
private def mappingEquivalenceObjects (R : PresheafAmbient.presheaves.{u, w} A ⟶ C) :
    ObjectProperty (PresheafAmbient.presheaves.{u, w} A).HomotopyCategory :=
  fun Y ↦ ∀ a : A _⦋0⦌, W (LeanFormalizations.Quasicategories.rightMappingSpaceMap R
    (ULift.up (printedYonedaVertex a)) (HomotopyCategory.objEquiv Y))

variable [C.Quasicategory] {R : PresheafAmbient.presheaves.{u, w} A ⟶ C}

/-- `R` induces equivalences on mapping spaces with target in `mappingEquivalenceObjects R`. -/
private theorem geometric_rightMappingSpaceMap_of_target (hR : PreservesSmallColimits.{u} R)
    (X Y : (PresheafAmbient.presheaves.{u, w} A) _⦋0⦌)
    (hY : mappingEquivalenceObjects R (HomotopyCategory.mk Y)) :
    W (LeanFormalizations.Quasicategories.rightMappingSpaceMap R X Y) := by
  obtain ⟨X, rfl⟩ := ULift.up_surjective X
  let q := liftedDensityCone.{u, w} A X
  let := printedYonedaDensityIndex_degreewiseSmall A X
  let := IndAmbient.small_lift.{u + 1, w, u} (printedYonedaDensityIndex A X)
  have hq := liftedDensityCone_colimit.{u, w} A X
  rw [← liftedDensityCone_apex.{u, w} A X]
  apply geometric_rightMappingSpaceMap_of_colimit R q Y hq (hR q hq)
  intro k
  obtain ⟨a, ha⟩ := liftedDensityCone_vertex.{u, w} A X k
  change W (LeanFormalizations.Quasicategories.rightMappingSpaceMap R
    ((colimitConeDiagram q).app (op ⦋0⦌) k) Y)
  rw [ha]
  exact hY a

private theorem isFullyFaithful_mappingEquivalenceObjects (hR : PreservesSmallColimits.{u} R) :
    SimplicialMap.IsFullyFaithful
      ((fullSubcategory _ (mappingEquivalenceObjects R)).ι ≫ R) := by
  let i := (fullSubcategory _ (mappingEquivalenceObjects R)).ι
  have hi : SimplicialMap.IsFullyFaithful i := isFullyFaithful_fullSubcategory_ι _
  refine (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
    _).2 fun X Y ↦ ?_
  let := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex X Y
  let := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
    ((i ≫ R).app (op ⦋0⦌) X) ((i ≫ R).app (op ⦋0⦌) Y)
  apply (geometric_iff_homotopyInverse _).1
  rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences_of_homotopyInverse
      ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
        i).1 hi X Y))
    (geometric_rightMappingSpaceMap_of_target hR _ _
      ((mem_fullSubcategory_obj_zero _ _).1 Y.property))

/-- A small `κ`-filtered colimit of representable presheaves belongs to
`mappingEquivalenceObjects R` if `R` is fully faithful on representable presheaves and sends them
to `κ`-compact objects. -/
private theorem mappingEquivalenceObjects_colimitConeApex (hR : PreservesSmallColimits.{u} R)
    (hff : SimplicialMap.IsFullyFaithful (PresheafAmbient.yoneda.{u, w} A ≫ R))
    {κ : Cardinal.{s}}
    (hcompact : ∀ a, IsKappaCompactObject.{max (u + 1) w, s, u} κ
      ((PresheafAmbient.yoneda.{u, w} A ≫ R).app (op ⦋0⦌) a))
    {K : SSet.{max (u + 1) w}} [FunctorToTypes.Small.{u} K] (hK : IsKappaFiltered K κ)
    (d : K ⟶ ambientModel.{u, w} A)
    (q : simplicialRightCone K ⟶ PresheafAmbient.presheaves.{u, w} A) (hq : IsColimitDiagram q)
    (hbase : simplicialRightConeDiagram.app K ≫ q = d ≫ PresheafAmbient.yoneda.{u, w} A) :
    mappingEquivalenceObjects R (HomotopyCategory.mk (colimitConeApex q)) := by
  intro a
  refine geometric_rightMappingSpaceMap_of_compact_colimit R q _
    (isCompletelyCompact_ambientYoneda.{u, w} A a q hq)
    (geometric_fixedSource_of_isKappaCompactObject (hcompact (ULift.up (ULift.up a))) hK _
      (hR q hq)) fun k ↦ ?_
  obtain ⟨z, hz⟩ := ULift.up_surjective (d.app (op ⦋0⦌) k)
  obtain ⟨b, rfl⟩ := ULift.up_surjective z
  have hk : (simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k =
      ULift.up (printedYonedaVertex b) := by
    rw [hbase]
    change (PresheafAmbient.yoneda.{u, w} A).app (op ⦋0⦌) (d.app (op ⦋0⦌) k) = _
    rw [← hz]
    rfl
  rw [hk]
  exact geometric_on_yoneda_vertices A R hff a b

/-- Let `C` have small colimits and let `C` be `κ`-accessible. Then there are a small quasicategory
`A` and a functor `R` from presheaves on `A` to `C` which preserves small colimits, sends the
representable presheaves to `κ`-compact objects, and restricts to an equivalence from a full
subcategory of presheaves to `C`. -/
private theorem exists_presheafPresentation (hC : AdmitsSmallColimits.{u} C) {κ : Cardinal.{s}}
    (hacc : IsKappaAccessibleQuasicategory.{max (u + 1) w, s, u} C κ) :
    ∃ (A : SSet.{u}) (R : PresheafAmbient.presheaves.{u, w} A ⟶ C),
      PreservesSmallColimits.{u} R ∧
      (∀ a, IsKappaCompactObject.{max (u + 1) w, s, u} κ
        ((PresheafAmbient.yoneda.{u, w} A ≫ R).app (op ⦋0⦌) a)) ∧
      ∃ P : ObjectProperty (PresheafAmbient.presheaves.{u, w} A).HomotopyCategory,
        categoricalEquivalences ((fullSubcategory _ P).ι ≫ R) := by
  obtain ⟨-, B, _, _, g, hg, hgc, hgen⟩ := hacc
  obtain ⟨A, _, ⟨e⟩⟩ := exists_smallModel_quasicategory.{u, w} B
  have := quasicategory_lifted.{u, w} A
  obtain ⟨R, hR', hRg⟩ := (isFreeCocompletion_yoneda.{u, w} A).exists_extension
    (D := C) (fun {K} hK d ↦ @hC K hK d) (g := e.hom ≫ g)
    (fun _ _ h ↦ (Set.notMem_empty _ h).elim)
  have hR : PreservesSmallColimits.{u} R := fun {K} hK ↦ hR' hK
  have hff : SimplicialMap.IsFullyFaithful (PresheafAmbient.yoneda.{u, w} A ≫ R) :=
    isFullyFaithful_of_areHomotopic hRg.symm (isFullyFaithful_comp_iso e hg)
  have hcompact (a) : IsKappaCompactObject.{max (u + 1) w, s, u} κ
      ((PresheafAmbient.yoneda.{u, w} A ≫ R).app (op ⦋0⦌) a) := by
    obtain ⟨i⟩ := hRg.nonempty_iso_app a
    exact (hgc _).of_iso i.symm
  let P := mappingEquivalenceObjects R
  refine ⟨A, R, @hR, hcompact, P, categoricalEquivalences_of_isFullyFaithful
    (isFullyFaithful_mappingEquivalenceObjects @hR) ⟨fun y ↦ ?_⟩⟩
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
  obtain ⟨K, _, hK, d, c, hbase, hc, ⟨i⟩⟩ := hgen x
  obtain ⟨q, hq, hqc⟩ := admitsSmallColimits_presheaves.{u, w} A
    ((d ≫ e.inv) ≫ PresheafAmbient.yoneda.{u, w} A)
  let z : (fullSubcategory _ P : SSet.{max (u + 1) w}) _⦋0⦌ := ⟨colimitConeApex q,
    (mem_fullSubcategory_obj_zero _ _).2
      (mappingEquivalenceObjects_colimitConeApex @hR hff hcompact hK _ q hqc hq)⟩
  have h : AreHomotopic (q ≫ R) c := areHomotopic_cones_of_base (hR q hqc) hc (by
    rw [← Category.assoc, hq, hbase, Category.assoc]
    have h := hRg.comp_left (d ≫ e.inv)
    rwa [Category.assoc d e.inv (e.hom ≫ g), e.inv_hom_id_assoc] at h)
  obtain ⟨j⟩ := h.nonempty_iso_app (simplicialRightConeVertex K)
  exact ⟨HomotopyCategory.mk z, ⟨j ≪≫ i⟩⟩

end Presentation

/-! ### The criterion in a common ambient universe -/

set_option backward.isDefEq.respectTransparency false in
/-- The nontrivial direction of the criterion, for functors in a common ambient universe. -/
private theorem preservesSmallColimits_of_compactColimits_ambient {C D : SSet.{max (u + 1) w}}
    [C.Quasicategory] [D.Quasicategory] (hC : AdmitsSmallColimits.{u} C) {κ : Cardinal.{s}}
    (hacc : IsKappaAccessibleQuasicategory.{max (u + 1) w, s, u} C κ) {f : C ⟶ D}
    (hf : ∀ {J : SSet.{max (u + 1) w}} [FunctorToTypes.Small.{u} J], IsKappaFiltered J κ →
      ∀ c : simplicialRightCone J ⟶ C, IsColimitDiagram c → IsColimitDiagram (c ≫ f))
    (hsmall : ∀ {K : SSet.{max (u + 1) w}}, IsKappaSmall K κ →
      ∀ c : simplicialRightCone K ⟶ C, IsColimitDiagram c →
        (∀ k : K _⦋0⦌, IsKappaCompactObject.{max (u + 1) w, s, u} κ
          ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) → IsColimitDiagram (c ≫ f)) :
    PreservesSmallColimits.{u} f := by
  have hκ := hacc.1.isRegular
  obtain ⟨A, R, hR, hRc, P, hE⟩ := exists_presheafPresentation @hC hacc
  -- Colimits of small diagrams of compact objects which come from `A` are preserved.
  have hdiag {K : SSet.{max (u + 1) w}} [FunctorToTypes.Small.{u} K]
      (p : K ⟶ ambientModel.{u, w} A) (c : simplicialRightCone K ⟶ C) (hc : IsColimitDiagram c)
      (hbase : simplicialRightConeDiagram.app K ≫ c = p ≫ PresheafAmbient.yoneda.{u, w} A ≫ R) :
      IsColimitDiagram (c ≫ f) := by
    refine isColimitDiagram_comp_of_smallSubcomplexes hκ @hf c hc fun V ↦ ?_
    have : FunctorToTypes.Small.{u} V.val.toSSet := fun d ↦
      small_of_injective (f := (Subtype.val : V.val.obj d → K.obj d)) Subtype.val_injective
    obtain ⟨q, hq, hqc⟩ := hC (V.val.ι ≫ simplicialRightConeDiagram.app K ≫ c)
    refine ⟨q, hq, hqc, hsmall V.property q hqc fun k ↦ ?_⟩
    rw [hq, hbase]
    exact hRc ((V.val.ι ≫ p).app (op ⦋0⦌) k)
  -- Hence `R ≫ f` is a left Kan extension of its restriction to the representable presheaves.
  have hRf : PreservesSmallColimits.{u} (R ≫ f) := by
    apply PresheafAmbient.preservesSmallColimits_of_isPointwiseLeftKan A
    intro X
    have := PresheafAmbient.densityIndex_small.{u, w} A X
    have h := hdiag (K := PresheafAmbient.densityIndex.{u, w} A X)
      (PointwiseKanExtension.linkProjection (PresheafAmbient.yoneda.{u, w} A)
      (SSet.const (X := Δ[0]) X)) (PresheafAmbient.densityCone.{u, w} A X ≫ R)
      (@hR _ this _ (PresheafAmbient.isColimitDiagram_densityCone A X)) (by
        rw [← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ R) (PointwiseKanExtension.linkEvaluation_inl ..))
    let i := (PresheafAmbient.representables.{u, w} A).ι
    change IsColimitDiagram (PointwiseKanExtension.linkEvaluation i
      (SSet.yonedaEquiv.symm X) ≫ R ≫ f)
    rw [SSet.yonedaEquiv_symm_zero]
    apply (isColimitDiagram_restrict_iff (isCofinal_of_isCategoricalEquivalence
      (.of_categoricalEquivalences _
        (PresheafAmbient.categoricalEquivalences_densityToRepresentables A X))) _).2
    change IsColimitDiagram (simplicialRightConeFunctor.map
      (PresheafAmbient.densityToRepresentables A X) ≫
        PointwiseKanExtension.linkEvaluation (PresheafAmbient.representables A).ι
          (SSet.const X) ≫ R ≫ f)
    rw [← Category.assoc, PresheafAmbient.densityToRepresentables_evaluation, ← Category.assoc]
    exact h
  -- Every small diagram in `C` lifts to presheaves up to homotopy.
  intro K hK c hc
  have : (fullSubcategory _ P : SSet.{max (u + 1) w}).Quasicategory :=
    fullSubcategory_quasicategory _
  obtain ⟨g, -, hg⟩ := (categoricalEquivalences_iff_exists_inverse _).1 hE
  let p := simplicialRightConeDiagram.app K ≫ c
  obtain ⟨q, hq, hqc⟩ := admitsSmallColimits_presheaves.{u, w} A (K := K)
    (p ≫ g ≫ (fullSubcategory _ P).ι)
  have h : AreHomotopic (q ≫ R) c := areHomotopic_cones_of_base (hR q hqc) hc (by
    have h := ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hg).comp_left p
    rw [Category.comp_id] at h
    rw [← Category.assoc, hq]
    simpa only [Category.assoc] using h)
  refine (isColimitDiagram_iff_of_areHomotopic (h.comp_right f)).1 ?_
  rw [Category.assoc]
  exact hRf q hqc

/-! ### κ-small colimits of κ-compact objects -/

private theorem small_of_isKappaSmall {K : SSet.{v}} {κ : Cardinal.{u}} (hK : IsKappaSmall K κ) :
    FunctorToTypes.Small.{u} K := by
  have : Small.{u} K.N := (show HasCardinalLT K.N κ from hK).small
  intro d
  let f : (Σ x : K.N, d.unop ⟶ ⦋x.dim⦌) → K.obj d := fun ⟨x, a⟩ ↦ K.map a.op x.simplex
  apply small_of_surjective (f := f)
  obtain ⟨⟨n⟩⟩ := d
  intro x
  obtain ⟨m, a, _, y, hy⟩ := K.exists_nonDegenerate x
  exact ⟨⟨SSet.N.mk y.val y.property, a⟩, hy.symm⟩

/-- **HTT Corollary 5.3.4.15.** The colimit of a `κ`-small diagram of `κ`-compact objects is
`κ`-compact. Here `κ` is a cardinal in any universe below that of `C`. -/
theorem IsKappaCompactObject.of_isColimitDiagram_isKappaSmall {C K : SSet.{max u v}}
    {κ : Cardinal.{u}} (hC : HasSmallKappaFilteredColimits.{max u v, u, w} C κ)
    (hK : IsKappaSmall K κ) (c : simplicialRightCone K ⟶ C) (hc : IsColimitDiagram c)
    (hbase : ∀ k : K _⦋0⦌, IsKappaCompactObject.{max u v, u, w} κ
      ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) :
    IsKappaCompactObject.{max u v, u, w} κ (colimitConeApex c) :=
  isKappaCompactObject_lift_iff.{max u v, u, w, max u v}.1
    (IsKappaCompactObject.of_isColimitDiagram (κ := Cardinal.lift.{max u v} κ)
      (hasSmallKappaFilteredColimits_lift_iff.{max u v, u, w, max u v}.2 hC)
      ((hasCardinalLT_lift_iff K.N κ).2 hK) c hc
      fun k ↦ isKappaCompactObject_lift_iff.{max u v, u, w, max u v}.2 (hbase k))

/-- Preservation of `κ`-small colimits, tested on colimit cones. -/
theorem preservesKappaSmallColimits_iff_isColimitDiagram {C D : SSet.{v}} (f : C ⟶ D)
    (κ : Cardinal.{w}) :
    PreservesKappaSmallColimits f κ ↔ ∀ ⦃K : SSet.{v}⦄, IsKappaSmall K κ →
      ∀ c : simplicialRightCone K ⟶ C, IsColimitDiagram c → IsColimitDiagram (c ≫ f) := by
  refine ⟨fun h K hK c hc ↦ isColimitDiagram_postcomp_of_preservesKappaSmallColimits_stage h hK hc,
    fun h ↦ (preservesKappaSmallColimits_iff_isInfinityColimit f κ).2 fun K hK p c hc ↦ ?_⟩
  rw [isInfinityColimit_iff_isColimitDiagram, simplicialUndercategoryVertexEquiv_postcomp]
  exact h hK _ ((isInfinityColimit_iff_isColimitDiagram p c).1 hc)

section CompactObjects

variable {C : SSet.{max u v}} [C.Quasicategory] {κ : Cardinal.{u}}

instance quasicategory_kappaCompactObjects :
    (kappaCompactObjects.{max u v, u, u} C κ : SSet.{max u v}).Quasicategory :=
  fullSubcategory_quasicategory _

/-- Let `C` have small colimits. A `κ`-small diagram of `κ`-compact objects has a colimit in the
full subcategory of `κ`-compact objects, which is also a colimit in `C`. -/
theorem exists_isColimitDiagram_kappaCompactObjects (hC : AdmitsSmallColimits.{u} C)
    (hκ : κ.IsRegular) {K : SSet.{max u v}} (hK : IsKappaSmall K κ)
    (p : K ⟶ (kappaCompactObjects.{max u v, u, u} C κ : SSet.{max u v})) :
    ∃ c : simplicialRightCone K ⟶ (kappaCompactObjects.{max u v, u, u} C κ : SSet.{max u v}),
      simplicialRightConeDiagram.app K ≫ c = p ∧ IsColimitDiagram c ∧
        IsColimitDiagram (c ≫ (kappaCompactObjects.{max u v, u, u} C κ).ι) := by
  have := small_of_isKappaSmall hK
  obtain ⟨c, hbase, hc⟩ := hC (p ≫ (kappaCompactObjects.{max u v, u, u} C κ).ι)
  have hk (k : K _⦋0⦌) : IsKappaCompactObject.{max u v, u, u} κ
      ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k) := by
    rw [hbase]
    exact (mem_kappaCompactObjects_obj_zero _).1 (p.app (op ⦋0⦌) k).2
  have ha := IsKappaCompactObject.of_isColimitDiagram_isKappaSmall
    ⟨inferInstance, hκ, fun {_} _ _ d ↦ hC d⟩ hK c hc hk
  have hmem (x) : IsKappaCompactObject.{max u v, u, u} κ (c.app (op ⦋0⦌) x) := by
    rcases simplicialJoin_vertex_mem_range K Δ[0] x with ⟨k, rfl⟩ | ⟨y, rfl⟩
    · exact hk k
    · have hy : c.app (op ⦋0⦌) ((simplicialJoinInr K Δ[0]).app (op ⦋0⦌) y) = colimitConeApex c :=
        congrArg (fun z ↦ (simplicialJoinInr K Δ[0] ≫ c).app (op ⦋0⦌) z)
          (stdSimplex.objEquiv.injective
          (SimplexCategory.Hom.ext_zero_left _ _ (Subsingleton.elim (α := Fin 1) _ _)))
      rw [hy]
      exact ha
  let q : simplicialRightCone K ⟶ (kappaCompactObjects.{max u v, u, u} C κ : SSet.{max u v}) :=
    Subcomplex.lift c (range_le_fullSubcategory_of_vertices _ _ hmem)
  have hq : q ≫ (kappaCompactObjects.{max u v, u, u} C κ).ι = c := Subcomplex.lift_ι _ _
  refine ⟨q, ?_, isColimitDiagram_of_fullSubcategory _ q (hq.symm ▸ hc), hq.symm ▸ hc⟩
  rw [← cancel_mono (kappaCompactObjects.{max u v, u, u} C κ).ι, Category.assoc, hq, hbase]

/-- If `C` has small colimits, its full subcategory of `κ`-compact objects has `κ`-small
colimits. -/
theorem isKappaClosed_kappaCompactObjects (hC : AdmitsSmallColimits.{u} C) (hκ : κ.IsRegular) :
    IsKappaClosed (kappaCompactObjects.{max u v, u, u} C κ : SSet.{max u v}) κ := by
  refine ⟨inferInstance, hκ, fun {K} hK p ↦ ?_⟩
  obtain ⟨c, hbase, hc, -⟩ := exists_isColimitDiagram_kappaCompactObjects hC hκ hK p
  exact ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨c, hbase⟩,
    (isInfinityColimit_iff_isColimitDiagram _ _).2 (by rwa [Equiv.apply_symm_apply])⟩

/-- If `C` has small colimits, the inclusion of the `κ`-compact objects preserves and reflects
`κ`-small colimits. -/
theorem isColimitDiagram_comp_kappaCompactObjects_ι_iff (hC : AdmitsSmallColimits.{u} C)
    (hκ : κ.IsRegular) {K : SSet.{max u v}} (hK : IsKappaSmall K κ)
    (c : simplicialRightCone K ⟶ (kappaCompactObjects.{max u v, u, u} C κ : SSet.{max u v})) :
    IsColimitDiagram (c ≫ (kappaCompactObjects.{max u v, u, u} C κ).ι) ↔ IsColimitDiagram c := by
  refine ⟨isColimitDiagram_of_fullSubcategory _ c, fun hc ↦ ?_⟩
  obtain ⟨q, hbase, hq, hq'⟩ := exists_isColimitDiagram_kappaCompactObjects hC hκ hK
    (simplicialRightConeDiagram.app K ≫ c)
  exact (isColimitDiagram_iff_of_areHomotopic
    ((areHomotopic_of_isColimitDiagram_same_base hq hc hbase).comp_right _)).1 hq'

/-- If `C` has small colimits, the restriction of `f : C ⟶ D` to the `κ`-compact objects preserves
`κ`-small colimits exactly when `f` preserves the colimits in `C` of all `κ`-small diagrams of
`κ`-compact objects. -/
theorem preservesKappaSmallColimits_kappaCompactObjects_ι_comp_iff
    (hC : AdmitsSmallColimits.{u} C) (hκ : κ.IsRegular) {D : SSet.{max u v}} [D.Quasicategory]
    (f : C ⟶ D) :
    PreservesKappaSmallColimits ((kappaCompactObjects.{max u v, u, u} C κ).ι ≫ f) κ ↔
      ∀ ⦃K : SSet.{max u v}⦄, IsKappaSmall K κ → ∀ c : simplicialRightCone K ⟶ C,
        IsColimitDiagram c → (∀ k : K _⦋0⦌, IsKappaCompactObject.{max u v, u, u} κ
          ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) →
        IsColimitDiagram (c ≫ f) := by
  rw [preservesKappaSmallColimits_iff_isColimitDiagram]
  constructor
  · intro h K hK c hc hk
    let i := (kappaCompactObjects.{max u v, u, u} C κ).ι
    let p : K ⟶ (kappaCompactObjects.{max u v, u, u} C κ : SSet.{max u v}) :=
      Subcomplex.lift (simplicialRightConeDiagram.app K ≫ c)
        (range_le_fullSubcategory_of_vertices _ _ hk)
    have hp : p ≫ i = simplicialRightConeDiagram.app K ≫ c := Subcomplex.lift_ι _ _
    obtain ⟨q, hbase, hq, hq'⟩ := exists_isColimitDiagram_kappaCompactObjects hC hκ hK p
    have hqc : AreHomotopic (q ≫ i) c := areHomotopic_of_isColimitDiagram_same_base hq' hc (by
      rw [← Category.assoc, hbase, hp])
    refine (isColimitDiagram_iff_of_areHomotopic (hqc.comp_right f)).1 ?_
    rw [Category.assoc]
    exact h hK q hq
  · intro h K hK c hc
    have hc' := (isColimitDiagram_comp_kappaCompactObjects_ι_iff hC hκ hK c).2 hc
    refine Category.assoc c _ f ▸ h hK _ hc' fun k ↦ ?_
    exact (mem_kappaCompactObjects_obj_zero _).1
      ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k).2

end CompactObjects

/-! ### The criterion -/

/-- A small cone in a universe lift is the lift of a small cone, up to an isomorphism of its
shape. -/
private theorem exists_cone_descent {C : SSet.{max u v}} {K : SSet.{max u v + 1}}
    [FunctorToTypes.Small.{u} K]
    (c : simplicialRightCone K ⟶ (SSet.uliftFunctor.{max u v + 1, max u v}).obj C) :
    ∃ (J : SSet.{max u v}) (_ : FunctorToTypes.Small.{u} J)
      (e : (SSet.uliftFunctor.{max u v + 1, max u v}).obj J ≅ K) (q : simplicialRightCone J ⟶ C),
      IndAmbient.liftCone.{max u v, max u v + 1} q = simplicialRightConeFunctor.map e.hom ≫ c := by
  have : FunctorToTypes.Small.{max u v} K := fun d ↦ by
    have : Small.{u} (K.obj d) := ‹FunctorToTypes.Small.{u} K› d
    exact Small.mk' ((equivShrink (K.obj d)).trans Equiv.ulift.{v}.symm)
  let e := IndAmbient.shrinkLiftIso.{max u v, max u v + 1} K
  exact ⟨FunctorToTypes.shrink.{max u v} K, fun d ↦
    have : Small.{u} (K.obj d) := ‹FunctorToTypes.Small.{u} K› d
    small_of_injective ((e.app d).toEquiv.injective.comp ULift.up_injective), e, _,
    IndAmbient.liftCone_descendCone _⟩

set_option backward.isDefEq.respectTransparency false in
/-- Preservation of a colimit cone in a universe lift is tested on the descended cone. -/
private theorem isColimitDiagram_descent {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    {K : SSet.{max v w}} {J : SSet.{v}}
    {c : simplicialRightCone K ⟶ (SSet.uliftFunctor.{w, v}).obj C}
    {e : (SSet.uliftFunctor.{w, v}).obj J ≅ K} {q : simplicialRightCone J ⟶ C}
    (h : IndAmbient.liftCone.{v, w} q = simplicialRightConeFunctor.map e.hom ≫ c)
    (f : C ⟶ D) :
    IsColimitDiagram (c ≫ (SSet.uliftFunctor.{w, v}).map f) ↔
      IsColimitDiagram (q ≫ f) := by
  have : ((SSet.uliftFunctor.{w, v}).obj D).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff D).2 inferInstance
  have hf : IndAmbient.liftCone.{v, w} (q ≫ f) =
      simplicialRightConeFunctor.map e.hom ≫
        c ≫ (SSet.uliftFunctor.{w, v}).map f := by
    rw [← Category.assoc, ← h, IndAmbient.liftCone, IndAmbient.liftCone, Category.assoc]
    exact congrArg (_ ≫ ·) (Functor.map_comp _ q f)
  rw [← IndAmbient.isColimitDiagram_liftCone_iff.{v, w} (q ≫ f), hf]
  exact isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom)
    (c ≫ (SSet.uliftFunctor.{w, v}).map f)

/-- **HTT Proposition 5.5.1.9.** Let `C` be a `κ`-accessible ∞-category with small colimits. A
functor `f : C ⟶ D` to an ∞-category preserves small colimits if and only if it is `κ`-continuous
and its restriction to the full subcategory of `κ`-compact objects preserves `κ`-small colimits.
Nothing is assumed about colimits in `D`. -/
theorem preservesSmallColimits_iff_isSmallKappaContinuous_and_kappaCompactObjects
    {C D : SSet.{max u v}} [C.Quasicategory] [D.Quasicategory] {κ : Cardinal.{u}}
    (hacc : IsKappaAccessibleQuasicategory.{max u v, u, u} C κ)
    (hC : AdmitsSmallColimits.{u} C) (f : C ⟶ D) :
    PreservesSmallColimits.{u} f ↔ IsSmallKappaContinuous.{max u v, u, u} f κ ∧
      PreservesKappaSmallColimits ((kappaCompactObjects.{max u v, u, u} C κ).ι ≫ f) κ := by
  have hκ := hacc.1.isRegular
  rw [preservesKappaSmallColimits_kappaCompactObjects_ι_comp_iff hC hκ]
  constructor
  · intro h
    refine ⟨⟨hacc.1, inferInstance, fun {K} hK _ c hc ↦ @h K hK c hc⟩, fun K hK c hc _ ↦ ?_⟩
    have := small_of_isKappaSmall hK
    exact h c hc
  · rintro ⟨hf, hsmall⟩
    let L := SSet.uliftFunctor.{max u v + 1, max u v}
    have : (L.obj C).Quasicategory :=
      (LeanFormalizations.Quasicategories.quasicategory_ulift_iff C).2 inferInstance
    have : (L.obj D).Quasicategory :=
      (LeanFormalizations.Quasicategories.quasicategory_ulift_iff D).2 inferInstance
    suffices h : PreservesSmallColimits.{u} (L.map f) from
      fun {K} _ ↦ (preservesSmallColimits_ulift_iff.{u, v} f).1 (fun {K} _ ↦ h (K := K)) (K := K)
    apply preservesSmallColimits_of_compactColimits_ambient.{u, max u v + 1, u}
      ((admitsSmallColimits_ulift_iff.{u, v} C).2 hC)
      ((isKappaAccessibleQuasicategory_ulift_iff.{u, v, u} C κ).2 hacc)
    · intro K _ hK c hc
      obtain ⟨J, _, e, q, hq⟩ := exists_cone_descent.{u, v} c
      rw [isColimitDiagram_descent hq f]
      refine hf.preserves_colimit (K := J) ((isKappaFiltered_iff_shared _ _).2
        ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff J κ).1
          ((LeanFormalizations.Quasicategories.isKappaFiltered_iff_of_iso e κ).2
            ((isKappaFiltered_iff_shared _ _).1 hK)))) q ?_
      rw [← IndAmbient.isColimitDiagram_liftCone_iff.{max u v, max u v + 1} q, hq]
      exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) c).1 hc
    · intro K hK c hc hk
      have := small_of_isKappaSmall hK
      obtain ⟨J, _, e, q, hq⟩ := exists_cone_descent.{u, v} c
      rw [isColimitDiagram_descent hq f]
      refine hsmall ((LeanFormalizations.Quasicategories.isKappaSmall_ulift_iff _ _).1
        (hK.of_mono e.hom)) q ?_ fun j ↦ ?_
      · rw [← IndAmbient.isColimitDiagram_liftCone_iff.{max u v, max u v + 1} q, hq]
        exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) c).1 hc
      · refine (isKappaCompactObject_ulift_iff.{u, v, u} C κ _).1 ?_
        have hj : simplicialRightConeDiagram.app _ ≫ IndAmbient.liftCone.{max u v, max u v + 1} q =
            e.hom ≫ simplicialRightConeDiagram.app K ≫ c := by
          rw [hq, ← Category.assoc, ← simplicialRightConeDiagram.naturality, Functor.id_map,
            Category.assoc]
        rw [IndAmbient.liftCone_diagram] at hj
        let j' : (L.obj J) _⦋0⦌ := ULift.up j
        have hj' := congrArg (fun t : L.obj J ⟶ L.obj C ↦ t.app (op ⦋0⦌) j') hj
        exact (congrArg (IsKappaCompactObject.{max u v + 1, u, u} κ) hj').mpr
          (hk (e.hom.app (op ⦋0⦌) j'))

/-- **HTT Proposition 5.5.1.9**, as printed: `C` is presentable and `κ`-accessible. The
presentability of `D` is not needed. -/
theorem IsPresentableQuasicategory.preservesSmallColimits_iff {C D : SSet.{max u v}}
    [C.Quasicategory] [D.Quasicategory] (hC : IsPresentableQuasicategory.{u, max u v} C)
    {κ : Cardinal.{u}} (hacc : IsKappaAccessibleQuasicategory.{max u v, u, u} C κ) (f : C ⟶ D) :
    PreservesSmallColimits.{u} f ↔ IsSmallKappaContinuous.{max u v, u, u} f κ ∧
      PreservesKappaSmallColimits ((kappaCompactObjects.{max u v, u, u} C κ).ι ≫ f) κ :=
  preservesSmallColimits_iff_isSmallKappaContinuous_and_kappaCompactObjects hacc hC.2 f

/-- The case `κ = ω` of **HTT Proposition 5.5.1.9**: a functor out of a compactly generated
∞-category preserves small colimits if and only if it preserves small filtered colimits and the
colimits of finite diagrams of compact objects. -/
theorem preservesSmallColimits_iff_filteredColimits_and_finiteColimits_compactObjects
    {C D : SSet.{max u v}} [C.Quasicategory] [D.Quasicategory]
    (hacc : IsKappaAccessibleQuasicategory.{max u v, u, u} C Cardinal.aleph0)
    (hC : AdmitsSmallColimits.{u} C) (f : C ⟶ D) :
    PreservesSmallColimits.{u} f ↔ IsSmallKappaContinuous.{max u v, u, u} f Cardinal.aleph0 ∧
      ∀ ⦃K : SSet.{max u v}⦄ [K.Finite] (c : simplicialRightCone K ⟶ C), IsColimitDiagram c →
        (∀ k : K _⦋0⦌, IsKappaCompactObject.{max u v, u, u} Cardinal.aleph0
          ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) →
        IsColimitDiagram (c ≫ f) := by
  rw [preservesSmallColimits_iff_isSmallKappaContinuous_and_kappaCompactObjects hacc hC,
    preservesKappaSmallColimits_kappaCompactObjects_ι_comp_iff hC hacc.1.isRegular]
  simp only [LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff]

end

end HigherToposTheory
