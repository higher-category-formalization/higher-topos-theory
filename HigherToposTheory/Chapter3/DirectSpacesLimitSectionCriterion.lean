module

public import HigherToposTheory.Chapter4.NativeClassifiedLeftFibrationLimits
import HigherToposTheory.Chapter1.EnrichedDiagramClassesComplete
import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter4.CofinalityColimitCharacterization
import HigherToposTheory.Chapter4.KanQuillenConeMappingTests
import HigherToposTheory.Chapter4.LeftConeCofinalReduction
import HigherToposTheory.Chapter4.ModelCategorySmallDiagramCones
import HigherToposTheory.Chapter4.OriginalOrdinaryStrictModelComparison
import HigherToposTheory.Chapter4.RelativeNerveOppositeValues
import HigherToposTheory.Chapter4.SmallDiagramNerveReduction
import HigherToposTheory.Chapter4.StrictKanLimitRecognition
import all HigherToposTheory.Chapter4.StrictKanHomotopyLimits
import all HigherToposTheory.Chapter4.StrictKanColimitRecognition
import all HigherToposTheory.Chapter4.StrictKanLimitRecognition
import all HigherToposTheory.Chapter4.ClassifiedLeftFibrationLimits
import all HigherToposTheory.Chapter4.NativeClassifiedLeftFibrationLimits
import all HigherToposTheory.Chapter4.NativeKanEnrichedPresheafModels
import all HigherToposTheory.Chapter1.ProperDiagramModelCategories
import HigherToposTheory.Chapter6.LeftExactLocalizations.SuppliedConeComparison
import all HigherToposTheory.Chapter6.LeftExactLocalizations.SuppliedConeComparison
import HigherToposTheory.Chapter7.CoherentSpaceSheaves
import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Direct proof of Corollary 3.3.3.3 by adapting Proposition 3.3.3.1

[HTT Remark 3.3.3.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=234)
(April 9, 2017, printed p. 216, PDF p. 234) observes that one can adapt the proof of
Proposition 3.3.3.1 (printed pp. 214–215) to give a direct proof of Corollary 3.3.3.3
(characterizing limit diagrams in the ∞-category of spaces by section spaces of classified
left fibrations), bypassing both Proposition 3.3.3.1 and the inclusion `S ⊆ Cat∞`.

We formalize this adapted proof as an independent proof of Corollary 3.3.3.3. It uses
neither Proposition 3.3.3.1 (`isLimitDiagram_opposite_iff_cartesianSectionPullbackRestriction`)
nor the Book's pointed-classifier proof of Corollary 3.3.3.3
(`isLimitDiagram_iff_pointedSectionRestriction`, `isLimitDiagram_iff_classifiedSectionRestriction`,
`isLimitDiagram_iff_classifiedSectionRestriction_native`):

1. **Cofinal nerve reduction (HTT Proposition 4.2.3.14):** choose a small category `C` and a
   left cofinal map `f : N(C) ⟶ K` (`exists_isLeftCofinal_nerve`). Both `f` and its left-cone
   extension `f◁ : N(C)◁ ⟶ K◁` are left cofinal, so they preserve and reflect both the limit
   condition (HTT Proposition 4.1.1.8) and the homotopy-equivalence condition on section spaces.
2. **Rigidification and injectively fibrant replacement:** using the injective strict-diagram
   comparison (`OriginalOrdinaryStrictModelComparison.nonempty_injectiveOfSimplicialModel`) for
   `SSet` with the Kan–Quillen model structure on the ordinary left cone `C̄ = [0] ⋆ C`, replace
   the diagram `N(C̄) ⟶ S` along a coherent isomorphism cylinder by the nerve of an injectively
   fibrant strict diagram `G : C̄ ⥤ SSet` (whose values are Kan complexes). Both endpoints of the
   coherent cylinder are left anodyne, hence left cofinal, preserving both conditions.
3. **Straightening / unstraightening via the relative nerve:** identify the classified left
   fibration of `G` with `relativeNerveProjection G` (`strictKanDiagram_relativeNerve_classifies`
   and `relativeNerve_covariantZigzag_opFunctor`). Via the left adjoint to the relative nerve and
   injective fibrancy of `G`, restriction of sections from `N(C̄)` to `N(C)` is a homotopy
   equivalence if and only if the canonical map `G(v) ⟶ lim_C (G|_C)` is a weak equivalence,
   i.e., `G` exhibits `G(v)` as a homotopy limit of `G|_C` (`isHomotopyLimit_kanQuillen_iff`).
4. **Homotopy limit recognition (HTT Theorem 4.2.4.1):** by the limit form of Theorem 4.2.4.1
   (`isLimitDiagram_strictKanConeNerve_iff_isHomotopyLimit_of_recognition`), `G` exhibits `G(v)`
   as a homotopy limit of `G|_C` if and only if its nerve is a limit diagram in `S`.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits
open MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories HigherToposTheory.RelativeNerve
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory

noncomputable section

universe u v

set_option backward.isDefEq.respectTransparency false

/-! ### Step 1: Left-cofinal reduction on section spaces and limit diagrams -/

private theorem isLeftCofinal_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    IsLeftCofinal f :=
  (isLeftCofinal_iff_isCofinal_opFunctor f).2 (isCofinal_of_isIso _)

private theorem isLeftCofinal_ulift_iff {X Y : SSet.{u}} (f : X ⟶ Y) :
    IsLeftCofinal ((SSet.uliftFunctor.{v, u}).map f) ↔ IsLeftCofinal f := by
  rw [isLeftCofinal_iff_isCofinal_opFunctor, isLeftCofinal_iff_isCofinal_opFunctor]
  let L := SSet.uliftFunctor.{v, u}
  let eX : (L.obj X).op ≅ L.obj X.op :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)
  let eY : (L.obj Y).op ≅ L.obj Y.op :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)
  have h : SSet.opFunctor.map (L.map f) =
      eX.hom ≫ L.map (SSet.opFunctor.map f) ≫ eY.inv := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  have h1 : IsCofinal (SSet.opFunctor.map (L.map f)) ↔ IsCofinal (L.map (SSet.opFunctor.map f)) := by
    rw [h]
    constructor
    · intro h'
      have h'' := (isCofinal_of_isIso eX.inv).comp (h'.comp (isCofinal_of_isIso eY.hom))
      simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using h''
    · intro h'
      exact (isCofinal_of_isIso eX.hom).comp (h'.comp (isCofinal_of_isIso eY.inv))
  exact h1.trans (isCofinal_cofinalLift_iff.{u, v} (SSet.opFunctor.map f))

/-- A square of Kan complexes whose vertical maps have simplicial homotopy inverses has
top horizontal map homotopy invertible iff its bottom horizontal map is. -/
private theorem hasSimplicialHomotopyInverse_iff_of_square {A B C D : SSet.{u}}
    [A.KanComplex] [B.KanComplex] [C.KanComplex] [D.KanComplex]
    {t : A ⟶ B} {b : C ⟶ D} {l : A ⟶ C} {r : B ⟶ D}
    (hl : HasSimplicialHomotopyInverse l) (hr : HasSimplicialHomotopyInverse r)
    (hcomm : t ≫ r = l ≫ b) :
    HasSimplicialHomotopyInverse t ↔ HasSimplicialHomotopyInverse b := by
  have htwo : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  rw [← geometric_iff_homotopyInverse t, ← geometric_iff_homotopyInverse b]
  have hl' := (geometric_iff_homotopyInverse l).2 hl
  have hr' := (geometric_iff_homotopyInverse r).2 hr
  constructor
  · intro ht
    exact simplicialGeometricWeakEquivalences.of_precomp _ _ hl'
      (hcomm ▸ simplicialGeometricWeakEquivalences.comp_mem _ _ ht hr')
  · intro hb
    exact simplicialGeometricWeakEquivalences.of_postcomp _ _ hr'
      (hcomm.symm ▸ simplicialGeometricWeakEquivalences.comp_mem _ _ hl' hb)

private theorem sectionSpaceRestrictTo_eq_restriction {E S A B : SSet.{u}} (p : E ⟶ S)
    {g : B ⟶ S} {g' : A ⟶ S} (k : A ⟶ B) (h : k ≫ g = g') :
    sectionSpaceRestrictTo p k h =
      sectionSpaceRestriction k p g ≫ eqToHom (congrArg (sectionSpace p) h) := by
  cases h
  apply pullback.hom_ext
  · simp only [eqToHom_refl, Category.comp_id, sectionSpaceRestrictTo_fst,
      sectionSpaceRestriction, pullback.lift_fst]
  · simp only [eqToHom_refl, Category.comp_id, sectionSpaceRestrictTo_snd,
      sectionSpaceRestriction, pullback.lift_snd]

/-- Precomposing a section restriction along a commutative square of left-cofinal maps
preserves and reflects homotopy invertibility of the restriction map. -/
private theorem hasSimplicialHomotopyInverse_sectionRestriction_iff_of_leftCofinal
    {E S A B A' B' : SSet.{u}} {p : E ⟶ S} (hp : leftFibrations p)
    {i : A ⟶ B} {i' : A' ⟶ B'} {gA : A' ⟶ A} {gB : B' ⟶ B}
    (hA : IsLeftCofinal gA) (hB : IsLeftCofinal gB) (hsq : gA ≫ i = i' ≫ gB) (b : B ⟶ S) :
    HasSimplicialHomotopyInverse (sectionSpaceRestriction i p b) ↔
      HasSimplicialHomotopyInverse (sectionSpaceRestriction i' p (gB ≫ b)) := by
  let : (sectionSpace p b).KanComplex := kanComplex_sectionSpace_left hp b
  let : (sectionSpace p (i ≫ b)).KanComplex := kanComplex_sectionSpace_left hp _
  let : (sectionSpace p (gB ≫ b)).KanComplex := kanComplex_sectionSpace_left hp _
  let : (sectionSpace p (gA ≫ i ≫ b)).KanComplex := kanComplex_sectionSpace_left hp _
  let : (sectionSpace p (i' ≫ gB ≫ b)).KanComplex := kanComplex_sectionSpace_left hp _
  have heq : gA ≫ i ≫ b = i' ≫ gB ≫ b := by
    rw [← Category.assoc, hsq, Category.assoc]
  let rMap : sectionSpace p (i ≫ b) ⟶ sectionSpace p (i' ≫ gB ≫ b) :=
    sectionSpaceRestrictTo p gA heq
  have hrEq : rMap = sectionSpaceRestriction gA p (i ≫ b) ≫
      eqToHom (congrArg (sectionSpace p) heq) :=
    sectionSpaceRestrictTo_eq_restriction p gA heq
  have hcomm : sectionSpaceRestriction i p b ≫ rMap =
      sectionSpaceRestriction gB p b ≫ sectionSpaceRestriction i' p (gB ≫ b) := by
    apply pullback.hom_ext
    · simp only [rMap, Category.assoc, sectionSpaceRestrictTo_fst, sectionSpaceRestriction,
        pullback.lift_fst, pullback.lift_fst_assoc]
      change pullback.fst _ _ ≫ ((pre i).app E ≫ (pre gA).app E) =
        pullback.fst _ _ ≫ ((pre gB).app E ≫ (pre i').app E)
      rw [← NatTrans.comp_app, ← pre_map, hsq, pre_map, NatTrans.comp_app]
    · simp only [rMap, Category.assoc, sectionSpaceRestrictTo_snd, sectionSpaceRestriction,
        pullback.lift_snd]
  have hr : HasSimplicialHomotopyInverse rMap := by
    have htwo : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
      rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
      infer_instance
    rw [hrEq, ← geometric_iff_homotopyInverse]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _
      ((geometric_iff_homotopyInverse _).2 (hA.hasSimplicialHomotopyInverse_restriction hp (i ≫ b)))
      (simplicialGeometricWeakEquivalences.of_isIso _)
  exact hasSimplicialHomotopyInverse_iff_of_square
    (hB.hasSimplicialHomotopyInverse_restriction hp b) hr hcomm

/-- Reindexing along a left-cofinal map `g : L ⟶ K` preserves and reflects both the limit
property and homotopy invertibility of pointed section restriction. -/
private theorem limit_and_sections_iff_of_isLeftCofinal {L K : SSet.{u + 1}}
    {g : L ⟶ K} (hg : IsLeftCofinal g) (q : simplicialLeftCone K ⟶ spaces.{u}) :
    (IsLimitDiagram q ↔ IsLimitDiagram (simplicialLeftConeFunctor.map g ≫ q)) ∧
    (HasSimplicialHomotopyInverse
        (sectionSpaceRestriction (simplicialLeftConeDiagram.app K) pointedSpacesProjection q) ↔
      HasSimplicialHomotopyInverse
        (sectionSpaceRestriction (simplicialLeftConeDiagram.app L) pointedSpacesProjection
          (simplicialLeftConeFunctor.map g ≫ q))) := by
  refine ⟨?_, ?_⟩
  · exact isLimitDiagram_restrict_iff_of_op_cofinal
      ((isLeftCofinal_iff_isCofinal_opFunctor g).1 hg) q
  · exact hasSimplicialHomotopyInverse_sectionRestriction_iff_of_leftCofinal
      leftFibrations_pointedSpacesProjection hg (isLeftCofinal_simplicialLeftConeFunctor_map g)
      (simplicialLeftConeDiagram.naturality g) q

/-- Reindexing along a coherent isomorphism cylinder `H : K◁ ⊗ J ⟶ spaces` preserves and
reflects both the limit property and homotopy invertibility of pointed section restriction. -/
private theorem limit_and_sections_iff_of_coherentCylinder {K : SSet.{u + 1}}
    (H : simplicialLeftCone K ⊗ SSet.coherentIso.{u + 1} ⟶ spaces.{u}) :
    (IsLimitDiagram (lift (𝟙 (simplicialLeftCone K)) (SSet.const coherentIso.x₀) ≫ H) ↔
      IsLimitDiagram (lift (𝟙 (simplicialLeftCone K)) (SSet.const coherentIso.x₁) ≫ H)) ∧
    (HasSimplicialHomotopyInverse
        (sectionSpaceRestriction (simplicialLeftConeDiagram.app K) pointedSpacesProjection
          (lift (𝟙 (simplicialLeftCone K)) (SSet.const coherentIso.x₀) ≫ H)) ↔
      HasSimplicialHomotopyInverse
        (sectionSpaceRestriction (simplicialLeftConeDiagram.app K) pointedSpacesProjection
          (lift (𝟙 (simplicialLeftCone K)) (SSet.const coherentIso.x₁) ≫ H))) := by
  refine ⟨isLimitDiagram_iff_of_coherentCylinder H, ?_⟩
  let i := simplicialLeftConeDiagram.app K
  let j := i ▷ SSet.coherentIso.{u + 1}
  have haux (v : SSet.coherentIso.{u + 1} _⦋0⦌)
      (hv : leftAnodyneExtensions (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ SSet.coherentIso.{u + 1})) :
      HasSimplicialHomotopyInverse (sectionSpaceRestriction j pointedSpacesProjection H) ↔
        HasSimplicialHomotopyInverse
          (sectionSpaceRestriction i pointedSpacesProjection
            (lift (𝟙 (simplicialLeftCone K)) (SSet.const v) ≫ H)) :=
    hasSimplicialHomotopyInverse_sectionRestriction_iff_of_leftCofinal
      leftFibrations_pointedSpacesProjection
      (isLeftCofinal_of_leftAnodyne (leftAnodyne_coherent_endpoint K v hv))
      (isLeftCofinal_of_leftAnodyne (leftAnodyne_coherent_endpoint (simplicialLeftCone K) v hv))
      (by apply CartesianMonoidalCategory.hom_ext <;> simp [j]) H
  exact (haux _ (SSet.coherentIso.sourceInclusion_eq_const ▸
      leftAnodyneExtensions_coherentSource)).symm.trans
    (haux _ leftAnodyneExtensions_coherentTarget)

/-! ### Step 2: Cartesian self-enrichment comparison and injective rigidification -/

section CartesianSelfEnrichment

/-- A private type alias for `SSet.{u}` carrying the Cartesian closed self-enrichment
`MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}` so that it never collides with
`SimplicialObject.instSimplicialCategorySSet` on `KanCat.{u}` and `spaces.{u}`. -/
private def KanCart : Type (u + 1) := SSet.{u}

private local instance kanCartCategory : Category.{u} KanCart.{u} :=
  inferInstanceAs (Category.{u} SSet.{u})

private local instance kanCartModel : ModelCategory KanCart.{u} :=
  kanQuillenModelCategory.{u}

private local instance kanCartEnriched : EnrichedOrdinaryCategory SSet.{u} KanCart.{u} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

private local instance kanCartLocallyPresentable : IsLocallyPresentable.{u} KanCart.{u} :=
  KanModelStructure.combinatorial.{u}.1

private local instance kanCartHasLimits : HasLimitsOfSize.{u, u} KanCart.{u} :=
  inferInstanceAs (HasLimitsOfSize.{u, u} SSet.{u})

private local instance kanCartHasProducts : HasProducts.{u} KanCart.{u} :=
  inferInstanceAs (HasProducts.{u} SSet.{u})

private theorem kanCart_isSimplicialModelCategory :
    IsSimplicialModelCategory.{u} KanCart.{u} :=
  isSimplicialModelCategory_kanQuillen.{u}

attribute [local instance] CategoryTheory.uliftCategory uliftEnrichment

private theorem sset_monoidalClosed_id_eq_functorHom_id (X : SSet.{u}) :
    MonoidalClosed.id X =
      @eId SSet.{u} _ _ SSet.{u} SimplicialObject.instSimplicialCategorySSet.toEnrichedCategory X := by
  apply MonoidalClosed.uncurry_injective
  ext n ⟨x, _⟩
  rfl

private theorem sset_monoidalClosed_comp_eq_functorHom_comp (X Y Z : SSet.{u}) :
    MonoidalClosed.comp X Y Z =
      @eComp SSet.{u} _ _ SSet.{u} SimplicialObject.instSimplicialCategorySSet.toEnrichedCategory
        X Y Z := by
  apply MonoidalClosed.uncurry_injective
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  rintro ⟨x, f, g⟩
  rfl

/-- Identify bifibrant objects of `KanCart.{u}` with `KanCat.{u}`. -/
private def kanCartBifibrantToKan :
    EnrichedFunctor SSet.{u} (BifibrantObjectsSimplicial KanCart.{u}) KanCat.{u} where
  obj X :=
    let s : SSet.{u} := (ForgetEnrichment.to SSet.{u} X).down.obj
    ⟨s, (kanQuillen_isFibrant_iff_kanComplex s).1 (ForgetEnrichment.to SSet.{u} X).down.property.2⟩
  map _ _ := 𝟙 _
  map_id X := by
    change MonoidalClosed.id _ ≫ 𝟙 _ = _
    rw [Category.comp_id]
    exact sset_monoidalClosed_id_eq_functorHom_id _
  map_comp X Y Z := by
    change MonoidalClosed.comp _ _ _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ _
    simp only [id_tensorHom_id, Category.id_comp, Category.comp_id]
    exact sset_monoidalClosed_comp_eq_functorHom_comp _ _ _

private def kanToKanCartBifibrant :
    EnrichedFunctor SSet.{u} KanCat.{u} (BifibrantObjectsSimplicial KanCart.{u}) where
  obj X := ForgetEnrichment.of SSet.{u} (ULift.up ⟨(X.obj : KanCart.{u}),
    (isCofibrant_iff_of_isInitial (initial.to X.obj) initialIsInitial).2
      ((modelCategoryQuillen.cofibration_iff _).2 inferInstance),
    (kanQuillen_isFibrant_iff_kanComplex X.obj).2 X.property⟩)
  map _ _ := 𝟙 _
  map_id X := by
    change (@eId SSet.{u} _ _ SSet.{u}
      SimplicialObject.instSimplicialCategorySSet.toEnrichedCategory X.obj) ≫ 𝟙 _ =
      MonoidalClosed.id X.obj
    rw [Category.comp_id]
    exact (sset_monoidalClosed_id_eq_functorHom_id X.obj).symm
  map_comp X Y Z := by
    change (@eComp SSet.{u} _ _ SSet.{u}
      SimplicialObject.instSimplicialCategorySSet.toEnrichedCategory X.obj Y.obj Z.obj) ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ MonoidalClosed.comp X.obj Y.obj Z.obj
    simp only [id_tensorHom_id, Category.id_comp, Category.comp_id]
    exact (sset_monoidalClosed_comp_eq_functorHom_comp X.obj Y.obj Z.obj).symm

/-- The coherent nerve of bifibrant simplicial sets under the Cartesian closed self-enrichment
is strictly isomorphic to `spaces.{u}`. -/
private def kanCartBifibrantNerveIso : modelBifibrantNerve.{u, u + 1, u} KanCart.{u} ≅ spaces.{u} :=
  modelBifibrantNerveIso KanCart.{u} ≪≫
    { hom := SimplicialNerve.map kanCartBifibrantToKan
      inv := SimplicialNerve.map kanToKanCartBifibrant
      hom_inv_id := by
        ext n F
        refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun X Y ↦ ?_
        change (F.map X Y ≫ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = F.map X Y
        simp only [Category.comp_id]
      inv_hom_id := by
        ext n F
        refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun X Y ↦ ?_
        change (F.map X Y ≫ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = F.map X Y
        simp only [Category.comp_id] }

private theorem bifibrantDiagramNerve_comp_kanCartBifibrantNerveIso
    {J : Type u} [SmallCategory J] (G : J ⥤ KanCart.{u})
    (hG : ∀ j, ((G.obj j : SSet.{u})).KanComplex)
    (hB : ∀ j, IsCofibrant (G.obj j) ∧ IsFibrant (G.obj j)) :
    bifibrantDiagramNerve (pointwiseBifibrantDiagram G hB) ≫
        kanCartBifibrantNerveIso.hom =
      strictKanDiagramNerve (G : J ⥤ SSet.{u}) hG := by
  let G' : J ⥤ BifibrantObjectsSimplicial KanCart.{u} :=
    pointwiseBifibrantDiagram G hB ⋙ bifibrantOrdinary KanCart.{u}
  have hG' : G' ⋙ underlyingFunctor kanCartBifibrantToKan =
      strictKanDiagram (G : J ⥤ SSet.{u}) hG :=
    CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro σ
  have hA : (modelBifibrantNerveIso KanCart.{u}).hom.app d
      ((bifibrantDiagramNerve (pointwiseBifibrantDiagram G hB)).app d σ) =
        ordinaryChainSimplex (σ.down ⋙ G') := by
    apply (enrichedFunctorTransportEquiv (SSet.uliftFunctor.{u + 1, u})
      fullyFaithfulSSetULift).injective
    change enrichedFunctorTransport (SSet.uliftFunctor.{u + 1, u})
      (nerveSimplexEquiv (BifibrantObjectsSimplicial KanCart.{u}) d
        (ordinaryChainSimplex (σ.down ⋙ G' ⋙ liftedOrdinary KanCart.{u}))) =
      enrichedFunctorTransport (SSet.uliftFunctor.{u + 1, u}) (ordinaryChainSimplex (σ.down ⋙ G'))
    rw [nerveSimplexEquiv_transport]
    exact (OriginalOrdinaryStrictModelComparison.transport_chain G' σ.down).symm
  change (SimplicialNerve.map kanCartBifibrantToKan).app d
    ((modelBifibrantNerveIso KanCart.{u}).hom.app d
      ((bifibrantDiagramNerve (pointwiseBifibrantDiagram G hB)).app d σ)) =
    ordinaryChainSimplex (σ.down ⋙ strictKanDiagram (G : J ⥤ SSet.{u}) hG)
  rw [hA]
  change (ordinaryChainSimplex (σ.down ⋙ G')).comp SSet.{u} kanCartBifibrantToKan = _
  rw [ordinaryChainSimplex_comp, ← hG']
  rfl

/-- Every diagram `ULift (N(D)) ⟶ spaces.{u}` on the nerve of a small category `D` is
equivalent in the function space to `strictKanDiagramNerve G hG` for an injectively fibrant
strict diagram `G : D ⥤ SSet.{u}`. -/
private theorem exists_injectivelyFibrant_strictRepresentative {D : Type u} [SmallCategory D]
    (q : (SSet.uliftFunctor.{u + 1, u}).obj (nerve D) ⟶ spaces.{u}) :
    ∃ (G : D ⥤ SSet.{u}) (_ : letI := kanQuillenModelCategory.{u}; IsInjectivelyFibrant G)
      (hG : ∀ j, (G.obj j).KanComplex),
      functionSpaceIsoClass (strictKanDiagramNerve G hG) = functionSpaceIsoClass q := by
  obtain ⟨_, hSmallI, hSmallJ, _, _⟩ := KanModelStructure.combinatorial.{u}
  let I₀ : MorphismProperty KanCart.{u} := modelCategoryQuillen.I.{u}
  let J₀ : MorphismProperty KanCart.{u} := modelCategoryQuillen.J.{u}
  let : MorphismProperty.IsSmall.{u} I₀ := hSmallI
  let : MorphismProperty.IsSmall.{u} J₀ := hSmallJ
  have hI₀ : I₀.rlp = trivialFibrations KanCart.{u} := kanBoundary_rlp
  have hJ₀ : J₀.rlp = fibrations KanCart.{u} := modelCategoryQuillen.fibrations_eq.symm
  have hInjectiveLe : injectiveFibrations D KanCart.{u} ≤ projectiveFibrations D KanCart.{u} := by
    let P := projectiveDiagramModelCategory D KanCart.{u} I₀ J₀ hI₀ hJ₀
    let : ModelCategory (D ⥤ KanCart.{u}) := P
    obtain ⟨hF, hW, hC⟩ := projectiveDiagramModelCategory_classes I₀ J₀ hI₀ hJ₀ (J := D)
    rw [← hF, ← trivialCofibrations_rlp, injectiveFibrations, trivialCofibrations, hC, hW]
    exact antitone_rlp (inf_le_inf_right _ projectiveCofibrations_le_injectiveCofibrations)
  obtain ⟨M, _, _, _, _, hC, hW, hF, _, _, _⟩ :=
    exists_injectiveDiagramModelCategory D KanCart.{u} I₀ J₀ hI₀ hJ₀
  let : ModelCategory (D ⥤ KanCart.{u}) := M
  have hPoint : fibrations (D ⥤ KanCart.{u}) ≤ projectiveFibrations D KanCart.{u} :=
    hF ▸ hInjectiveLe
  obtain ⟨cmp⟩ := OriginalOrdinaryStrictModelComparison.nonempty_injectiveOfSimplicialModel.{u, u + 1}
    kanCart_isSimplicialModelCategory I₀ J₀ hI₀ hJ₀ hC hF hPoint
  let : (modelBifibrantNerve.{u, u + 1, u} KanCart.{u}).Quasicategory :=
    bifibrantNerve_quasicategory.{u, u + 1, u, 0} KanCart.{u} kanCart_isSimplicialModelCategory
  obtain ⟨x, hx⟩ := exists_diagram_representative cmp.isCategoricalEquivalence
    (q ≫ kanCartBifibrantNerveIso.inv)
  let G : D ⥤ KanCart.{u} := (cmp.representative x).obj
  let : IsCofibrant G := (cmp.representative x).property.1
  let : IsFibrant G := (cmp.representative x).property.2
  have hInj : IsInjectivelyFibrant G := by
    change injectiveFibrations D KanCart.{u} _
    rw [← hF, ← fibration_iff]
    exact (isFibrant_iff_of_isTerminal _ (Functor.isTerminalConst D terminalIsTerminal)).1 inferInstance
  have hB : ∀ j, IsCofibrant (G.obj j) ∧ IsFibrant (G.obj j) :=
    diagram_pointwise_bifibrant hC.le hPoint G
  have hG : ∀ j, ((G.obj j : SSet.{u})).KanComplex := fun j ↦
    (kanQuillen_isFibrant_iff_kanComplex (G.obj j)).1 (hB j).2
  rw [cmp.comparison_vertex x] at hx
  refine ⟨(G : D ⥤ SSet.{u}), hInj, hG, ?_⟩
  rw [← bifibrantDiagramNerve_comp_kanCartBifibrantNerveIso G hG hB]
  rw [← post_functionSpaceIsoClass, hx, post_functionSpaceIsoClass,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

end CartesianSelfEnrichment

/-! ### Step 3 & 4: Injectively fibrant strict cone via relative nerve and Theorem 4.2.4.1 -/

section StrictConeComparison

attribute [local instance] kanQuillenModelCategory

private theorem coneExtendToLeftCone_valueCone_eq {C : Type u} [SmallCategory C]
    (G : OrdinaryLeftCone C ⥤ SSet.{u}) :
    coneExtendToLeftCone (valueCone G) = G := by
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro x
    cases x with
    | left i =>
      obtain ⟨j⟩ := i
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rfl
    | right a => rfl
  · intro x y f
    cases x with
    | left i =>
      obtain ⟨i⟩ := i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      cases y with
      | left j =>
        obtain ⟨j⟩ := j
        obtain rfl : j = 0 := Subsingleton.elim _ _
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        have hf : f = 𝟙 (OrdinaryLeftCone.apex C) :=
          (OrdinaryLeftCone.apexIsInitial C).hom_ext _ _
        rw [hf, G.map_id]
        rfl
      | right a =>
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        have hf : f = Join.edge (ULift.up 0) a :=
          (OrdinaryLeftCone.apexIsInitial C).hom_ext _ _
        rw [hf]
        rfl
    | right a =>
      cases y with
      | left j => exact PEmpty.elim f
      | right b =>
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        rfl

/-- The adapted proof on an injectively fibrant strict diagram `G : OrdinaryLeftCone C ⥤ SSet`:
the pointed-spaces section test matches sections of `relativeNerveProjection G`, which by the
relative-nerve left adjoint and injective fibrancy tests whether `valueCone G` is a homotopy
limit, which by HTT Theorem 4.2.4.1 (`isLimitDiagram_strictKanConeNerve_iff_isHomotopyLimit_of_recognition`)
matches `IsLimitDiagram` in `spaces`. -/
private theorem isLimitDiagram_iff_pointedSectionRestriction_of_injectivelyFibrant
    {C : Type u} [SmallCategory C] (G : OrdinaryLeftCone C ⥤ SSet.{u})
    (hInj : IsInjectivelyFibrant G) (hG : ∀ x, (G.obj x).KanComplex) :
    IsLimitDiagram (strictKanCone (nerveLeftCone (OrdinaryLeftCone.cone C)) G hG) ↔
      HasSimplicialHomotopyInverse
        (sectionSpaceRestriction
          (simplicialLeftConeDiagram.app ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)))
          pointedSpacesProjection
          (strictKanCone (nerveLeftCone (OrdinaryLeftCone.cone C)) G hG)) := by
  let F : C ⥤ SSet.{u} := OrdinaryLeftCone.incl C ⋙ G
  have hF : ∀ a, (F.obj a).KanComplex := fun a ↦ hG (Join.right a)
  have hc : (valueCone G).pt.KanComplex := hG (OrdinaryLeftCone.apex C)
  have hconeEq : strictKanCone (nerveLeftCone (OrdinaryLeftCone.cone C)) G hG =
      strictKanConeNerve (valueCone G) hF hc := by
    unfold strictKanConeNerve
    congr 1
    exact (coneExtendToLeftCone_valueCone_eq G).symm
  -- Step 4 (HTT Theorem 4.2.4.1): `IsLimitDiagram ↔ IsHomotopyLimit`.
  have h4241 : IsLimitDiagram (strictKanCone (nerveLeftCone (OrdinaryLeftCone.cone C)) G hG) ↔
      IsHomotopyLimit (valueCone G) := by
    rw [hconeEq]
    exact isLimitDiagram_strictKanConeNerve_iff_isHomotopyLimit_of_recognition
      (valueCone G) hF hc
  -- Step 3a: `IsHomotopyLimit (valueCone G) ↔` weak equivalence of `limit.lift _ (valueCone G)`.
  let R' : InjectiveFibrantReplacement F :=
    { diagram := F
      hom := 𝟙 F
      weakEquivalence := fun a ↦ (weakEquivalence_iff (𝟙 (F.obj a))).1 inferInstance
      fibrant := isCofiberedInSets_incl.injectiveFibrations_restriction _ hInj }
  have hHomLim : IsHomotopyLimit (valueCone G) ↔
      simplicialGeometricWeakEquivalences (limit.lift _ (valueCone G)) := by
    rw [isHomotopyLimit_kanQuillen_iff (valueCone G) R' (limit.isLimit F)]
    have hcomp : (limit.isLimit F).lift ((Cone.postcompose (𝟙 F)).obj (valueCone G)) =
        limit.lift F (valueCone G) := by
      apply limit.hom_ext
      intro a
      simp [limit.lift_π]
    rw [hcomp]
  -- Step 3b (Straightening/unstraightening via relative nerve left adjoint):
  -- `HasSimplicialHomotopyInverse (sectionSpaceRestriction incl (relativeNerve G)) ↔ IsHomotopyLimit`.
  have hRelNerve : HasSimplicialHomotopyInverse
        (sectionSpaceRestriction (nerveMap (OrdinaryLeftCone.incl C))
          (relativeNerveProjection G) (𝟙 _)) ↔
      IsHomotopyLimit (valueCone G) :=
    (hasInverse_iff _ hG _).trans
      ((sectionRestriction_iff_support hInj).trans
        ((support_iff_valueCone G).trans hHomLim.symm))
  -- Step 3c: Compare sections of `relativeNerveProjection G` with sections of `pointedSpacesProjection`
  -- along `strictKanCone (nerveLeftCone _) G hG` (without using Corollary 3.3.3.3).
  have hGop : ∀ x, ((G ⋙ SSet.opFunctor).obj x).KanComplex := fun x ↦ by
    let : (G.obj x).KanComplex := hG x
    exact inferInstanceAs (G.obj x).op.KanComplex
  let κ := nerveLeftCone (OrdinaryLeftCone.cone C)
  have hκ : strictKanCone κ G hG =
      ((liftLeftConeIso.{u, u + 1} (nerve C)).inv ≫ (SSet.uliftFunctor.{u + 1, u}).map κ) ≫
        strictKanDiagramNerve G hG :=
    (Category.assoc _ _ _).symm
  have hSecPointed : HasSimplicialHomotopyInverse
        (sectionSpaceRestriction
          (simplicialLeftConeDiagram.app ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)))
          pointedSpacesProjection (strictKanCone κ G hG)) ↔
      HasSimplicialHomotopyInverse
        (sectionSpaceRestriction (simplicialLeftConeDiagram.app (nerve C))
          (relativeNerveProjection G) κ) := by
    rw [hκ, sectionRestriction_iff_comp leftFibrations_pointedSpacesProjection]
    refine ((strictKanDiagram_relativeNerve_classifies G hG).sectionRestriction_iff _ _).symm.trans ?_
    refine (hasSimplicialHomotopyInverse_uliftSectionRestriction_iff
      (simplicialLeftConeDiagram.app (nerve C)) (leftFibrations_relativeNerveProjection _ hGop) κ
      (Iso.refl _) (liftLeftConeIso.{u, u + 1} (nerve C)) _ ?_).trans
      ((relativeNerve_covariantZigzag_opFunctor G hG).sectionRestriction_iff κ _)
    rw [Iso.refl_hom, Category.id_comp]
    exact liftLeftConeIso_inclusion.{u, u + 1} (nerve C)
  -- Step 3d: Identify `sectionSpaceRestriction i (relativeNerveProjection G) κ` with
  -- `sectionSpaceRestriction (nerveMap incl) (relativeNerveProjection G) (𝟙 _)`,
  -- since `κ = (ordinaryLeftConeIso C).inv` is an isomorphism (hence left cofinal).
  have hκ_cof : IsLeftCofinal κ := by
    change IsLeftCofinal (nerveLeftCone (OrdinaryLeftCone.cone C))
    rw [nerveLeftCone_ordinaryLeftCone]
    exact isLeftCofinal_of_isIso _
  have hSecCone : HasSimplicialHomotopyInverse
        (sectionSpaceRestriction (nerveMap (OrdinaryLeftCone.incl C))
          (relativeNerveProjection G) (𝟙 _)) ↔
      HasSimplicialHomotopyInverse
        (sectionSpaceRestriction (simplicialLeftConeDiagram.app (nerve C))
          (relativeNerveProjection G) κ) := by
    have h := hasSimplicialHomotopyInverse_sectionRestriction_iff_of_leftCofinal
      (leftFibrations_relativeNerveProjection G hG)
      (isLeftCofinal_of_isIso (𝟙 (nerve C))) hκ_cof
      (by rw [Category.id_comp, simplicialLeftConeDiagram_nerveLeftCone]) (𝟙 _)
    rw [Category.comp_id κ] at h
    exact h
  exact h4241.trans (hRelNerve.symm.trans (hSecCone.trans hSecPointed.symm))

end StrictConeComparison

/-! ### Full adapted proof of HTT Corollary 3.3.3.3 (HTT Remark 3.3.3.5) -/

/-- Direct proof of the pointed-spaces section criterion on a small index `K : SSet.{u}` by
adapting the proof of HTT Proposition 3.3.3.1 (cofinal nerve replacement, injective
rigidification, relative-nerve straightening/unstraightening, and Theorem 4.2.4.1). -/
theorem isLimitDiagram_iff_pointedSectionRestriction_viaStraightening {K : SSet.{u}}
    (q : simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj K) ⟶ spaces.{u}) :
    IsLimitDiagram q ↔ HasSimplicialHomotopyInverse
      (sectionSpaceRestriction
        (simplicialLeftConeDiagram.app ((SSet.uliftFunctor.{u + 1, u}).obj K))
        pointedSpacesProjection q) := by
  -- Step 1: Replace `K` by `N(C)` via a left-cofinal map (HTT Proposition 4.2.3.14).
  obtain ⟨C, _, f, hf⟩ := exists_isLeftCofinal_nerve K
  have hf_ul : IsLeftCofinal ((SSet.uliftFunctor.{u + 1, u}).map f) :=
    (isLeftCofinal_ulift_iff f).2 hf
  obtain ⟨hLim₁, hSec₁⟩ := limit_and_sections_iff_of_isLeftCofinal hf_ul q
  let q' : simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)) ⟶ spaces.{u} :=
    simplicialLeftConeFunctor.map ((SSet.uliftFunctor.{u + 1, u}).map f) ≫ q
  -- Step 2: Rigidify `q'` to an injectively fibrant strict diagram `G : OrdinaryLeftCone C ⥤ SSet`.
  let κ := nerveLeftCone (OrdinaryLeftCone.cone C)
  have hκ_eq : κ = (ordinaryLeftConeIso C).inv := nerveLeftCone_ordinaryLeftCone
  let e_cone : simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)) ≅
      (SSet.uliftFunctor.{u + 1, u}).obj (nerve (OrdinaryLeftCone C)) :=
    (liftLeftConeIso.{u, u + 1} (nerve C)).symm ≪≫
      (SSet.uliftFunctor.{u + 1, u}).mapIso (ordinaryLeftConeIso C).symm
  obtain ⟨G, hInj, hG, hIso⟩ :=
    exists_injectivelyFibrant_strictRepresentative (e_cone.inv ≫ q')
  obtain ⟨H, hH₀, hH₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq hIso
  let H' : simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)) ⊗
      SSet.coherentIso.{u + 1} ⟶ spaces.{u} :=
    (e_cone.hom ▷ SSet.coherentIso.{u + 1}) ≫ H
  have hH'₀ : lift (𝟙 (simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C))))
      (SSet.const coherentIso.x₀) ≫ H' = strictKanCone κ G hG := by
    have hs : lift (𝟙 (simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C))))
          (SSet.const coherentIso.x₀) ≫ (e_cone.hom ▷ SSet.coherentIso.{u + 1}) =
        e_cone.hom ≫ lift (𝟙 _) (SSet.const coherentIso.x₀) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [show lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ H' =
        (lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ (e_cone.hom ▷ SSet.coherentIso.{u + 1})) ≫ H
      from (Category.assoc _ _ _).symm, hs, Category.assoc, hH₀]
    change ((liftLeftConeIso.{u, u + 1} (nerve C)).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map (ordinaryLeftConeIso C).inv) ≫
      strictKanDiagramNerve G hG = _
    rw [← hκ_eq, Category.assoc]
    rfl
  have hH'₁ : lift (𝟙 (simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C))))
      (SSet.const coherentIso.x₁) ≫ H' = q' := by
    have hs : lift (𝟙 (simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C))))
          (SSet.const coherentIso.x₁) ≫ (e_cone.hom ▷ SSet.coherentIso.{u + 1}) =
        e_cone.hom ≫ lift (𝟙 _) (SSet.const coherentIso.x₁) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [show lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ H' =
        (lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ (e_cone.hom ▷ SSet.coherentIso.{u + 1})) ≫ H
      from (Category.assoc _ _ _).symm, hs, Category.assoc, hH₁, Iso.hom_inv_id_assoc]
  obtain ⟨hLim₂, hSec₂⟩ := limit_and_sections_iff_of_coherentCylinder H'
  rw [hH'₀, hH'₁] at hLim₂ hSec₂
  -- Steps 3 & 4: Conclude on the injectively fibrant strict diagram `G`.
  have hStrict := isLimitDiagram_iff_pointedSectionRestriction_of_injectivelyFibrant G hInj hG
  exact hLim₁.trans (hLim₂.symm.trans (hStrict.trans (hSec₂.trans hSec₁.symm)))

/-- **HTT Remark 3.3.3.5.** Direct proof of HTT Corollary 3.3.3.3 obtained by adapting the
proof of HTT Proposition 3.3.3.1 (cofinal replacement by the nerve of a small category via
Proposition 4.2.3.14, rigidification to an injectively fibrant strict diagram of Kan complexes,
section comparison via the relative nerve adjunction, and homotopy-limit recognition via
Theorem 4.2.4.1). This proof uses neither Proposition 3.3.3.1 nor the pointed-classifier proof
of Corollary 3.3.3.3. -/
theorem isLimitDiagram_iff_classifiedSectionRestriction_viaStraightening {K E : SSet.{u}}
    (q : simplicialLeftCone ((SSet.uliftFunctor.{max u v + 1, u}).obj K) ⟶ spaces.{max u v})
    (p : E ⟶ simplicialLeftCone K) (hp : leftFibrations p)
    (classified : LeftFibrationCovariantZigzag
      (Over.mk (uliftLeftConeProjection.{u, max u v + 1} p))
      (Over.mk (pullback.snd pointedSpacesProjection q))) :
    IsLimitDiagram q ↔ HasSimplicialHomotopyInverse
      (sectionSpaceRestriction (simplicialLeftConeDiagram.app K) p (𝟙 _)) := by
  let K' : SSet.{max u v} := (SSet.uliftFunctor.{max u v, u}).obj K
  let eK : (SSet.uliftFunctor.{max u v + 1, max u v}).obj K' ≅
      (SSet.uliftFunctor.{max u v + 1, u}).obj K :=
    NatIso.ofComponents (fun _ ↦ { hom := ↾fun x ↦ ULift.up x.down.down
                                   inv := ↾fun x ↦ ULift.up (ULift.up x.down) }) (fun _ ↦ rfl)
  let q' : simplicialLeftCone ((SSet.uliftFunctor.{max u v + 1, max u v}).obj K') ⟶
      spaces.{max u v} :=
    simplicialLeftConeFunctor.map eK.hom ≫ q
  have heK : IsLeftCofinal eK.hom := isLeftCofinal_of_isIso eK.hom
  obtain ⟨hLim, hSec⟩ := limit_and_sections_iff_of_isLeftCofinal heK q
  have hMain := isLimitDiagram_iff_pointedSectionRestriction_viaStraightening q'
  have hPointed : IsLimitDiagram q ↔ HasSimplicialHomotopyInverse
      (sectionSpaceRestriction
        (simplicialLeftConeDiagram.app ((SSet.uliftFunctor.{max u v + 1, u}).obj K))
        pointedSpacesProjection q) :=
    hLim.trans (hMain.trans hSec.symm)
  exact hPointed.trans
    ((sectionRestriction_iff_baseChange leftFibrations_pointedSpacesProjection q _).trans
      ((classified.sectionRestriction_iff (𝟙 _) _).symm.trans
        (hasSimplicialHomotopyInverse_uliftLeftConeSectionRestriction_iff p hp)))

/-- Direct proof of HTT Corollary 3.3.3.3 for a small simplicial set `K : SSet.{u + 1}` in
the classifier universe, obtained by adapting the proof of HTT Proposition 3.3.3.1. -/
theorem isLimitDiagram_iff_classifiedSectionRestriction_small_viaStraightening
    {K E : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (q : simplicialLeftCone K ⟶ spaces.{u}) (p : E ⟶ simplicialLeftCone K)
    (classified : LeftFibrationCovariantZigzag (Over.mk p)
      (Over.mk (pullback.snd pointedSpacesProjection q))) :
    IsLimitDiagram q ↔ HasSimplicialHomotopyInverse
      (sectionSpaceRestriction (simplicialLeftConeDiagram.app K) p (𝟙 _)) := by
  let e : (SSet.uliftFunctor.{u + 1, u}).obj (FunctorToTypes.shrink.{u} K) ≅ K :=
    simplicialShrinkLiftIsoMax.{u, u + 1} K
  have he : IsLeftCofinal e.hom := isLeftCofinal_of_isIso e.hom
  obtain ⟨hLim, hSec⟩ := limit_and_sections_iff_of_isLeftCofinal he q
  have hPointed : IsLimitDiagram q ↔ HasSimplicialHomotopyInverse
      (sectionSpaceRestriction (simplicialLeftConeDiagram.app K) pointedSpacesProjection q) :=
    hLim.trans ((isLimitDiagram_iff_pointedSectionRestriction_viaStraightening
      (simplicialLeftConeFunctor.map e.hom ≫ q)).trans hSec.symm)
  exact hPointed.trans
    ((sectionRestriction_iff_baseChange leftFibrations_pointedSpacesProjection q _).trans
      (classified.sectionRestriction_iff (𝟙 _) _).symm)

end

end HigherToposTheory
