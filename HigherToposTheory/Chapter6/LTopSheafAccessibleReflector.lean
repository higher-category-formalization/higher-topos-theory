module

public import HigherToposTheory.Chapter5.AccessibleQuasicategoryComparison
public import HigherToposTheory.Chapter5.AccessibleSmallSetLocalization
public import HigherToposTheory.Chapter5.FreeCocompletionExistence
public import HigherToposTheory.Chapter5.PresheafPresentability
public import HigherToposTheory.Chapter5.PresentableTensorProduct
public import HigherToposTheory.Chapter6.CompactObjectsEssentiallySmall
public import HigherToposTheory.Chapter6.LTopCoherentNerve
public import HigherToposTheory.Chapter6.LTopUniversalSheafMorphisms
public import HigherToposTheory.Chapter6.PresheafConeComparison
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter2.CoherentNerveRightMapping
import HigherToposTheory.Chapter2.RightMappingGeometricCounit
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.AccessibleLocalizationGenerators
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.LocalObjectsAndEquivalences
import HigherToposTheory.Chapter6.InfinityToposIsSemitopos
import HigherToposTheory.Chapter6.LTopLimits
import HigherToposTheory.Chapter6.PresheafToposCotensorExistence
import HigherToposTheory.Chapter6.PresheafToposCotensors
import HigherToposTheory.Chapter6.ToposSectionProperties
import all HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import all HigherToposTheory.Chapter6.LocalizationAccessibilityCriterion

/-!
# Accessible reflector onto sheaves on `LTopᵒᵖ`

This module constructs the accessible reflector `L : P_U(RTop) ⟶ Shv̂(LTopᵒᵖ)` toward
[HTT Lemma 6.3.5.21](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=646)
(April 9, 2017, printed pp. 628–629), following the accessible-localization route sketched by
`@Yonoha` in
[Hub #3665#issuecomment-8164999272](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3665#issuecomment-8164999272)
(2026-12-28):

1. **Essential `(u + 1)`-smallness of `LTop.{u}`**:
   - `isLocallySmallQuasicategory_LTop`: via `lTopNerveIso`, `kanComplex_lTopSimplicial_hom`, and
     `lTopHomIso`, every right mapping space of `LTop.{u}` is geometrically weakly equivalent to
     the `(u + 1)`-small Kan complex `inverseImageCore X Y`.
   - `small_isomorphismClasses_LTop`: every ∞-topos in universe `u` is presentable and hence
     equivalent to `LocalEquivalences.localSubcategory S` for a `u`-small quasicategory `A` and
     `u`-small set `S` of arrows in `P(A)` (`exists_smallSetPresheafLocalization`); such codes
     `(A, S)` form a `Type (u + 1)`, so the equivalence classes of objects of `LTop.{u}` are
     `(u + 1)`-small.
   - `isEssentiallySmallQuasicategory_LTop`, `exists_smallModel_LTop`, `rTopSmallModel`,
     `rTopSmallModelOpEquiv`: `LTop.{u}` is essentially `(u + 1)`-small, yielding a `(u + 1)`-small
     quasicategory `rTopSmallModel.{u}` modeling `RTop = LTopᵒᵖ` with a categorical equivalence
     `U(rTopSmallModelᵒᵖ) ⟶ LTop.{u}`.

2. **Presheaves and colimit-cone generators `S`**:
   - `lTopPresheaves.{u} := (ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1}` is categorically
     equivalent to `printedPresheaves rTopSmallModel.{u}`, hence presentable in universe `u + 1`
     (`isPresentableQuasicategory_lTopPresheaves`).
   - `lTopSheafDiagrams.{u}` collects all transported `u`-small colimit cones `χ_Y ∘ p₀` (including
     the empty cone `K₀ = ⊥`) across all ∞-topoi `Y` in universe `u`; because all `u`-small cones in
     the `(u + 1)`-small model `rTopSmallModel.{u}` form a `(u + 1)`-small set, this collection is
     `(u + 1)`-small (`small_lTopSheafDiagrams`).
   - `lTopSheafGenerators.{u}` is the resulting `(u + 1)`-small set `S` of comparison arrows
     `g : colim_i y(χ_Y U_i) ⟶ y(χ_Y U)` in `lTopPresheaves.{u}` (`lTopSheafGenerators_sound`,
     `lTopSheafGenerators_complete`, `exists_emptyCone_lTopSheafGenerator`).
   - `isLocal_lTopSheafGenerators_iff` and `localSubcategory_lTopSheafGenerators_eq`: a presheaf in
     `lTopPresheaves.{u}` is `S`-local if and only if it satisfies `IsLTopSheaf`, so
     `LocalEquivalences.localSubcategory lTopSheafGenerators.{u} = lTopSheaves.{u}`.

3. **Accessible reflector and presentability of `lTopSheaves.{u}`**:
   - `exists_accessibleReflector_lTopSheaves`, `lTopSheafReflector`,
     `isQuasicategoryLeftAdjoint_lTopSheafReflector`, `isPresentableQuasicategory_lTopSheaves`,
     `isIndPresentableQuasicategory_lTopSheaves`, `exists_kappaContinuous_lTopSheaves_ι`,
     `isEquivalenceEdge_comp_lTopSheafReflector_iff`: applying HTT Proposition 5.5.4.15
     (`LocalEquivalences.exists_smallSetLocalization`) to `lTopPresheaves.{u}` and
     `lTopSheafGenerators.{u}` produces the accessible reflector
     `L : lTopPresheaves.{u} ⟶ lTopSheaves.{u}` and establishes that `lTopSheaves.{u}` is a
     `(u + 1)`-presentable ∞-category.

Left exactness of `lTopSheafReflector` (and hence the large ∞-topos property of `lTopSheaves` and
`(u + 1)`-small colimit preservation of `lTopSheafRestriction`) is not claimed here; downstream in
`HigherToposTheory.Chapter6.LTopSheafLeftExactness`, these conclusions are proved conditionally
under the slice-pullback colimit charts assumption
`∀ g ∈ lTopSheafGenerators.{u}, HasSlicePullbackColimitCharts.{u} g`.

## Attribution

- Mathematical route (essential `U`-smallness via `exists_smallSetPresheafLocalization`,
  `isEssentiallySmallQuasicategory_iff_small_isomorphismClasses`, and `LTopCoherentNerve`;
  `U`-small colimit-cone generator set `S`; `S`-locality ↔ `IsLTopSheaf`; application of
  `exists_smallSetLocalization`): `@Yonoha`,
  `https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3665#issuecomment-8164999272`.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed MorphismProperty
  Opposite SSet
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.UniversalToposSheafMorphisms
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Local `(u + 1)`-smallness of `LTop.{u}` -/

private theorem small_uliftSSet_local {A : SSet.{u + 1}} :
    FunctorToTypes.Small.{u + 1} ((SSet.uliftFunctor.{u + 2, u + 1}).obj A) :=
  fun _ ↦ small_of_injective (f := ULift.down) ULift.down_injective

/-- Every right mapping space in `LTop.{u}` is essentially `(u + 1)`-small, because `LTop.{u}` is
isomorphic to the coherent nerve of `lTopSimplicial.{u}` whose enriched Homs are isomorphic to the
lifts of the `(u + 1)`-small Kan complexes `inverseImageCore X Y`. -/
theorem isLocallySmallQuasicategory_LTop :
    IsLocallySmallQuasicategory.{u + 1, u + 2} (LTop.{u} : SSet.{u + 2}) := by
  have : (simplicialNerveFunctor.obj lTopSimplicial.{u}).Quasicategory :=
    quasicategory_of_iso lTopNerveIso.{u}
  have hNerve : IsLocallySmallQuasicategory.{u + 1, u + 2}
      (simplicialNerveFunctor.obj lTopSimplicial.{u}) := by
    intro x y
    let X := coherentNerveVertexEquiv lTopSimplicial.{u} x
    let Y := coherentNerveVertexEquiv lTopSimplicial.{u} y
    have hx : (coherentNerveVertexEquiv lTopSimplicial.{u}).symm X = x :=
      (coherentNerveVertexEquiv _).symm_apply_apply x
    have hy : (coherentNerveVertexEquiv lTopSimplicial.{u}).symm Y = y :=
      (coherentNerveVertexEquiv _).symm_apply_apply y
    have : (X ⟶[SSet.{u + 2}] Y).KanComplex := kanComplex_lTopSimplicial_hom.{u} X Y
    let H : SSet.{u + 2} :=
      (SSet.uliftFunctor.{u + 2, u + 1}).obj (inverseImageCore X.val.1 Y.val.1)
    have : Y.val.1.Quasicategory := Y.val.2
    have : (inverseImageCore X.val.1 Y.val.1).KanComplex :=
      kanComplex_inverseImageCore X.val.1 Y.val.1
    have : H.KanComplex := (kanComplex_ulift_iff _).2 inferInstance
    let eHom : (X ⟶[SSet.{u + 2}] Y) ≅ H := lTopHomIso X Y
    let eRM : rightMappingSpace x y ≅
        (rightMappingSingular coherentRealizationObjectsIso).obj (X ⟶[SSet.{u + 2}] Y) :=
      eqToIso (by rw [hx, hy]) ≪≫ coherentNerveRightMappingIsoOfObjects (C := lTopSimplicial.{u}) X Y
    let f : H ⟶ rightMappingSpace x y :=
      eHom.inv ≫
        (projectionMate coherentRightMappingAdjunction coherentRightMappingProjection).app
          (X ⟶[SSet.{u + 2}] Y) ≫ eRM.inv
    have hIsoMate : IsIso (toKanHomotopyCategory.map
        ((projectionMate coherentRightMappingAdjunction coherentRightMappingProjection).app
          (X ⟶[SSet.{u + 2}] Y))) :=
      isIso_map_projectionMate coherentRightMappingAdjunction coherentRightMappingProjection
        isIso_map_coherentRightMappingProjection (X ⟶[SSet.{u + 2}] Y)
    have hIsoF : IsIso (toKanHomotopyCategory.map f) := by
      dsimp only [f]
      rw [Functor.map_comp, Functor.map_comp]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance
        (@IsIso.comp_isIso _ _ _ _ _ _ _ hIsoMate inferInstance)
    exact ⟨H, small_uliftSSet_local, inferInstance, f,
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).2 hIsoF⟩
  exact hNerve.of_categoricalEquivalences (categoricalEquivalences.of_isIso lTopNerveIso.{u}.hom)

/-! ### Section 2: Smallness of isomorphism classes of `LTop.{u}` and small model of `RTop` -/

private theorem delta_yonedaEquiv_local {C : SSet.{v}} {n : ℕ} (i : Fin (n + 2))
    (f : (Δ[n + 1] : SSet.{v}) ⟶ C) :
    C.δ i (SSet.yonedaEquiv f) = SSet.yonedaEquiv (stdSimplex.δ i ≫ f) :=
  SSet.yonedaEquiv_naturality (SimplexCategory.δ i) f

private theorem isLTopMorphism_of_categoricalEquivalences {X Y : SSet.{u + 1}}
    [X.Quasicategory] [Y.Quasicategory] {f : X ⟶ Y} (hf : SSet.categoricalEquivalences f) :
    IsLTopMorphism.{u} f :=
  ⟨fun {_} _ q hq ↦ (isColimitDiagram_comp_iff_of_categoricalEquivalences hf q).2 hq,
    fun {_} _ q hq ↦ (isLimitDiagram_comp_iff_of_categoricalEquivalences hf q).2 hq⟩

private theorem iso_in_LTop_of_categoricalEquivalences {x y : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    (e : (catInfinity.vertexEquiv x.val).1 ⟶ (catInfinity.vertexEquiv y.val).1)
    (he : SSet.categoricalEquivalences e) :
    Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) := by
  let X := catInfinity.vertexEquiv x.val
  let Y := catInfinity.vertexEquiv y.val
  have : X.1.Quasicategory := X.2
  have : Y.1.Quasicategory := Y.2
  have hXtop : IsInfinityTopos.{u, u + 1} X.1 := (mem_LTop_vertex_iff x.val).1 x.property
  have hYtop : IsInfinityTopos.{u, u + 1} Y.1 := (mem_LTop_vertex_iff y.val).1 y.property
  have hM : IsLTopMorphism.{u} e := isLTopMorphism_of_categoricalEquivalences he
  let m : (Δ[1] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} := ((catInfinity.edgeEquiv X Y).symm e).val
  have h1 : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv m)) = X := by
    rw [delta_yonedaEquiv_local]
    exact ((catInfinity.edgeEquiv X Y).symm e).property.1
  have h0 : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv m)) = Y := by
    rw [delta_yonedaEquiv_local]
    exact ((catInfinity.edgeEquiv X Y).symm e).property.2
  have hMem : SSet.yonedaEquiv m ∈ LTop.{u}.obj (op ⦋1⦌) := by
    rw [mem_LTop_edge_iff]
    refine ⟨h1.symm ▸ hXtop, h0.symm ▸ hYtop, ?_⟩
    have hEq : ∀ (A' B' : SmallQuasicategory.{u + 1}) (hA' : A' = X) (hB' : B' = Y)
        (ce : CoherentNerveEdge (show catInfinitySimplicial.{u + 1} from A') B'),
        ce.val = m → IsLTopMorphism.{u} (catInfinity.edgeEquiv A' B' ce) := by
      rintro _ _ rfl rfl ce hce
      have hce' : ce = (catInfinity.edgeEquiv X Y).symm e := Subtype.ext hce
      rw [hce', Equiv.apply_symm_apply]
      exact hM
    exact hEq _ _ h1 h0 _ (Equiv.symm_apply_apply SSet.yonedaEquiv m)
  let eL : (LTop.{u} : SSet.{u + 2}) _⦋1⦌ := ⟨SSet.yonedaEquiv m, hMem⟩
  have hIso : IsIso (HomotopyCategory.homMk (Edge.mk' eL)) :=
    isIso_LTop_edge_of_categoricalEquivalence hXtop hYtop he eL rfl
  have hSrc : (LTop.{u} : SSet.{u + 2}).δ (1 : Fin 2) eL = x :=
    Subtype.ext (catInfinity.vertexEquiv.injective h1)
  have hTgt : (LTop.{u} : SSet.{u + 2}).δ (0 : Fin 2) eL = y :=
    Subtype.ext (catInfinity.vertexEquiv.injective h0)
  exact ⟨eqToIso (congrArg HomotopyCategory.mk hSrc.symm) ≪≫
    asIso (HomotopyCategory.homMk (Edge.mk' eL)) ≪≫
    eqToIso (congrArg HomotopyCategory.mk hTgt)⟩

/-- A presentable ∞-category `X : SSet.{u + 1}` is categorically equivalent to
`LocalEquivalences.localSubcategory S` for some `u`-small quasicategory `A` and `u`-small set `S`
of arrows in `PresheafAmbient.presheaves.{u, 0} A`. -/
private theorem exists_presheafLocalizationModel {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsPresentableQuasicategory.{u, u + 1} X) :
    ∃ (A : SSet.{u})
      (S : Set ((Δ[1] : SSet.{u + 1}) ⟶ PresheafAmbient.presheaves.{u, 0} A))
      (f : X ⟶ (LocalEquivalences.localSubcategory S : SSet.{u + 1})),
      SSet.categoricalEquivalences f := by
  obtain ⟨A, hA, L, G, S, hS_small, hAdj, hG, hSat⟩ :=
    PresentableTensorProduct.exists_smallSetPresheafLocalization hX
  let PA := PresheafAmbient.presheaves.{u, 0} A
  have : PA.Quasicategory := PresheafAmbient.presheaves_quasicategory A
  have hPA_iso : printedPresheaves A ≅ PA :=
    NatIso.ofComponents (fun _ ↦ Equiv.ulift.{0, u + 1}.symm.toIso) (fun _ ↦ rfl)
  have hPA_pres : IsPresentableQuasicategory.{u, u + 1} PA :=
    (isPresentableQuasicategory_printedPresheaves A).of_categoricalEquivalences
      (categoricalEquivalences.of_isIso hPA_iso.hom)
  have hInvEq : stronglySaturatedClosure.{u + 1, u} S = invertedArrows L := by
    ext f
    rw [hSat f]
    have h := (mem_invertedArrows_iff f (edgeOfSimplicialMap f) rfl).trans
      (isIso_eEdge_iff ((edgeOfSimplicialMap f).map L))
    refine Iff.trans ?_ h.symm
    have he : ((edgeOfSimplicialMap f).map L).edge = (Edge.mk' (SSet.yonedaEquiv (f ≫ L))).edge := by
      rw [Edge.map_edge, Edge.mk'_edge, SSet.yonedaEquiv_comp]; rfl
    exact ⟨isIso_homMk_of_edge_eq _ _ he.symm, isIso_homMk_of_edge_eq _ _ he⟩
  have hSub : S ⊆ invertedArrows L :=
    hInvEq ▸ subset_stronglySaturatedClosure S
  have hLocalIff (z : PA _⦋0⦌) : LocalEquivalences.IsLocal S z ↔
      ∃ y : X _⦋0⦌, Nonempty (HomotopyCategory.mk z ≅ HomotopyCategory.mk (G.app (op ⦋0⦌) y)) := by
    rw [← isLocal_iff_of_stronglySaturatedClosure_eq hPA_pres.2 hSub hInvEq z]
    exact isLocal_invertedArrows_iff_mem_essImage hAdj hG z
  have hRange : Subcomplex.range G ≤ LocalEquivalences.localSubcategory S :=
    range_le_fullSubcategory_of_vertices _ _ fun y ↦ (hLocalIff _).2 ⟨y, ⟨Iso.refl _⟩⟩
  let G' : X ⟶ (LocalEquivalences.localSubcategory S : SSet.{u + 1}) := Subcomplex.lift G hRange
  have hG'ι : G' ≫ (LocalEquivalences.localSubcategory S).ι = G := Subcomplex.lift_ι G hRange
  have : (LocalEquivalences.localSubcategory S : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hG'ff : SimplicialMap.IsFullyFaithful G' := by
    intro x y
    have h1 : IsIso (simplicialGeometricWeakEquivalences.Q.map
        ((coherentRealization.map (G' ≫ (LocalEquivalences.localSubcategory S).ι)).map x y)) :=
      (hG'ι.symm ▸ hG) x y
    rw [coherentRealization.map_comp] at h1
    change IsIso (simplicialGeometricWeakEquivalences.Q.map
      ((coherentRealization.map G').map x y ≫
        (coherentRealization.map (LocalEquivalences.localSubcategory S).ι).map
          ((coherentRealization.map G').obj x) ((coherentRealization.map G').obj y))) at h1
    rw [Functor.map_comp] at h1
    have h2 : IsIso (simplicialGeometricWeakEquivalences.Q.map
        ((coherentRealization.map (LocalEquivalences.localSubcategory S).ι).map
          ((coherentRealization.map G').obj x) ((coherentRealization.map G').obj y))) :=
      isFullyFaithful_fullSubcategory_ι (LocalEquivalences.localObjects S) _ _
    exact IsIso.of_isIso_comp_right _
      (simplicialGeometricWeakEquivalences.Q.map
        ((coherentRealization.map (LocalEquivalences.localSubcategory S).ι).map
          ((coherentRealization.map G').obj x) ((coherentRealization.map G').obj y)))
  have hG'ess : (mapHomotopyCategory G').EssSurj := by
    refine ⟨fun z ↦ ?_⟩
    obtain ⟨z, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective z
    have hz : LocalEquivalences.IsLocal S z.val :=
      (mem_fullSubcategory_obj_zero _ z.val).1 z.property
    obtain ⟨y, ⟨iso⟩⟩ := (hLocalIff z.val).1 hz
    obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι (LocalEquivalences.localObjects S)).ordinary
    have hEq : (mapHomotopyCategory (LocalEquivalences.localSubcategory S).ι).obj
        ((mapHomotopyCategory G').obj (HomotopyCategory.mk y)) =
        HomotopyCategory.mk (G.app (op ⦋0⦌) y) := by
      change HomotopyCategory.mk ((G' ≫ (LocalEquivalences.localSubcategory S).ι).app (op ⦋0⦌) y) = _
      rw [hG'ι]
    refine ⟨HomotopyCategory.mk y, ⟨ff.preimageIso (eqToIso hEq ≪≫ iso.symm)⟩⟩
  have hG'cat : SSet.categoricalEquivalences G' :=
    categoricalEquivalences_of_isFullyFaithful hG'ff hG'ess
  exact ⟨A, S, G', hG'cat⟩

/-- The equivalence classes of objects of `LTop.{u}` form a `(u + 1)`-small set, because every
∞-topos in universe `u` is uniquely determined up to equivalence by a `u`-small presheaf
localization code `(A, S)` in `Type (u + 1)`. -/
theorem small_isomorphismClasses_LTop :
    Small.{u + 1} ((hoFunctor ⋙ isomorphismClasses).obj (LTop.{u} : SSet.{u + 2})) := by
  let Code : Type (u + 1) :=
    Σ A : SSet.{u}, Set ((Δ[1] : SSet.{u + 1}) ⟶ PresheafAmbient.presheaves.{u, 0} A)
  let ValidCode : Type (u + 1) :=
    { c : Code // ∃ (x : (LTop.{u} : SSet.{u + 2}) _⦋0⦌)
        (f : (catInfinity.vertexEquiv x.val).1 ⟶
          (LocalEquivalences.localSubcategory c.2 : SSet.{u + 1})),
        SSet.categoricalEquivalences f }
  let q : ValidCode → (hoFunctor ⋙ isomorphismClasses).obj (LTop.{u} : SSet.{u + 2}) :=
    fun c ↦ Quotient.mk (isIsomorphicSetoid _) (HomotopyCategory.mk c.property.choose)
  refine small_of_surjective (f := q) ?_
  apply Quotient.ind
  intro z
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective z
  let X := catInfinity.vertexEquiv x.val
  have : X.1.Quasicategory := X.2
  have hXtop : IsInfinityTopos.{u, u + 1} X.1 := (mem_LTop_vertex_iff x.val).1 x.property
  obtain ⟨A, S, fx, hfx⟩ := exists_presheafLocalizationModel
    (InfinityToposIsSemitopos.isPresentableQuasicategory_of_isInfinityTopos hXtop)
  let c : ValidCode := ⟨⟨A, S⟩, x, fx, hfx⟩
  refine ⟨c, ?_⟩
  let y := c.property.choose
  obtain ⟨fy, hfy⟩ := c.property.choose_spec
  let Y := catInfinity.vertexEquiv y.val
  have : Y.1.Quasicategory := Y.2
  have : (PresheafAmbient.presheaves.{u, 0} A).Quasicategory :=
    PresheafAmbient.presheaves_quasicategory A
  have : (LocalEquivalences.localSubcategory S : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  obtain ⟨fxInv, hfx1, hfx2⟩ := PresheafToposCotensors.exists_homotopyInverse hfx
  have hfxInv : SSet.categoricalEquivalences fxInv :=
    (SSet.categoricalEquivalences_iff_exists_inverse fxInv).2 ⟨fx,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hfx2,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hfx1⟩
  have hComp : SSet.categoricalEquivalences (fy ≫ fxInv) :=
    categoricalEquivalences.comp_mem _ _ hfy hfxInv
  exact Quotient.sound (iso_in_LTop_of_categoricalEquivalences (fy ≫ fxInv) hComp)

/-- `LTop.{u}` is an essentially `(u + 1)`-small quasicategory. -/
theorem isEssentiallySmallQuasicategory_LTop :
    IsEssentiallySmallQuasicategory.{u + 1, u + 2} (LTop.{u} : SSet.{u + 2}) :=
  isEssentiallySmallQuasicategory_iff_small_isomorphismClasses.2
    ⟨small_isomorphismClasses_LTop.{u}, isLocallySmallQuasicategory_LTop.{u}⟩

/-- There exists a `(u + 1)`-small quasicategory `C` modeling `RTop = LTopᵒᵖ`, i.e., equipped with
a categorical equivalence `U(Cᵒᵖ) ⟶ LTop.{u}`. -/
theorem exists_smallModel_LTop :
    ∃ (C : SSet.{u + 1}) (_ : C.Quasicategory)
      (ψ : (SSet.uliftFunctor.{u + 2, u + 1}).obj C.op ⟶ (LTop.{u} : SSet.{u + 2})),
      SSet.categoricalEquivalences ψ := by
  obtain ⟨M, hM, φ, hφ⟩ :=
    isEssentiallySmallQuasicategory_iff_exists_smallModel.{u + 1, u + 2}.1
      isEssentiallySmallQuasicategory_LTop.{u}
  have : M.Quasicategory := hM
  have : M.op.Quasicategory := quasicategory_op
  let e : (SSet.uliftFunctor.{u + 2, u + 1}).obj M.op.op ≅
      (SSet.uliftFunctor.{u + 2, u + 1}).obj M :=
    (SSet.uliftFunctor.{u + 2, u + 1}).mapIso (opFunctorCompOpFunctorIso.app M)
  exact ⟨M.op, inferInstance, e.hom ≫ φ,
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso e.hom) hφ⟩

/-- Chosen `(u + 1)`-small quasicategory modeling `RTop = LTopᵒᵖ`. -/
def rTopSmallModel : SSet.{u + 1} :=
  exists_smallModel_LTop.{u}.choose

instance quasicategory_rTopSmallModel : (rTopSmallModel.{u}).Quasicategory :=
  exists_smallModel_LTop.{u}.choose_spec.choose

/-- Categorical equivalence `U(rTopSmallModelᵒᵖ) ⟶ LTop.{u}` from the opposite of the small model
of `RTop` to `LTop.{u}`. -/
def rTopSmallModelOpEquiv :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj rTopSmallModel.{u}.op ⟶ (LTop.{u} : SSet.{u + 2}) :=
  exists_smallModel_LTop.{u}.choose_spec.choose_spec.choose

theorem categoricalEquivalences_rTopSmallModelOpEquiv :
    SSet.categoricalEquivalences rTopSmallModelOpEquiv.{u} :=
  exists_smallModel_LTop.{u}.choose_spec.choose_spec.choose_spec

private theorem exists_rTopSmallModelOpInv :
    ∃ g : (LTop.{u} : SSet.{u + 2}) ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj rTopSmallModel.{u}.op,
      AreHomotopic (rTopSmallModelOpEquiv.{u} ≫ g) (𝟙 _) ∧
      AreHomotopic (g ≫ rTopSmallModelOpEquiv.{u}) (𝟙 _) := by
  have : rTopSmallModel.{u}.op.Quasicategory := quasicategory_op
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj rTopSmallModel.{u}.op).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  exact PresheafToposCotensors.exists_homotopyInverse categoricalEquivalences_rTopSmallModelOpEquiv.{u}

/-- Homotopy inverse `LTop.{u} ⟶ U(rTopSmallModelᵒᵖ)` of `rTopSmallModelOpEquiv.{u}`. -/
def rTopSmallModelOpInv :
    (LTop.{u} : SSet.{u + 2}) ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj rTopSmallModel.{u}.op :=
  exists_rTopSmallModelOpInv.{u}.choose

theorem areHomotopic_rTopSmallModelOpEquiv_inv :
    AreHomotopic (rTopSmallModelOpEquiv.{u} ≫ rTopSmallModelOpInv.{u}) (𝟙 _) :=
  exists_rTopSmallModelOpInv.{u}.choose_spec.1

theorem areHomotopic_rTopSmallModelOpInv_equiv :
    AreHomotopic (rTopSmallModelOpInv.{u} ≫ rTopSmallModelOpEquiv.{u}) (𝟙 _) :=
  exists_rTopSmallModelOpInv.{u}.choose_spec.2

/-! ### Section 3: Presheaves on `RTop = LTopᵒᵖ` and transport across the small model -/

/-- The ∞-category `P_U(RTop) = Fun(LTop.{u}, spaces.{u + 1})` of `(u + 1)`-small space-valued
presheaves on `RTop = LTopᵒᵖ`, ambient to `lTopSheaves.{u}`. -/
abbrev lTopPresheaves : SSet.{u + 2} :=
  (ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1}

instance quasicategory_lTopPresheaves : lTopPresheaves.{u}.Quasicategory :=
  functorSimplicialSet_quasicategory (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}

/-- Restriction of presheaves from `LTop.{u}` to the `(u + 1)`-small model `rTopSmallModel.{u}`:
a categorical equivalence `lTopPresheaves.{u} ⟶ printedPresheaves rTopSmallModel.{u}`. -/
@[expose] def lTopPresheavesToModel :
    lTopPresheaves.{u} ⟶ printedPresheaves rTopSmallModel.{u} :=
  (pre rTopSmallModelOpEquiv.{u}).app spaces.{u + 1}

theorem categoricalEquivalences_lTopPresheavesToModel :
    SSet.categoricalEquivalences lTopPresheavesToModel.{u} :=
  (SSet.categoricalEquivalences_iff_pre rTopSmallModelOpEquiv.{u}).1
    categoricalEquivalences_rTopSmallModelOpEquiv.{u} spaces.{u + 1}

/-- Transport of presheaves from `printedPresheaves rTopSmallModel.{u}` back to
`lTopPresheaves.{u}`, given by precomposition with `rTopSmallModelOpInv.{u}`. -/
@[expose] def lTopPresheavesFromModel :
    printedPresheaves rTopSmallModel.{u} ⟶ lTopPresheaves.{u} :=
  (pre rTopSmallModelOpInv.{u}).app spaces.{u + 1}

theorem categoricalEquivalences_rTopSmallModelOpInv :
    SSet.categoricalEquivalences rTopSmallModelOpInv.{u} := by
  have : rTopSmallModel.{u}.op.Quasicategory := quasicategory_op
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj rTopSmallModel.{u}.op).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  exact (SSet.categoricalEquivalences_iff_exists_inverse rTopSmallModelOpInv.{u}).2
    ⟨rTopSmallModelOpEquiv.{u},
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 areHomotopic_rTopSmallModelOpInv_equiv.{u},
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 areHomotopic_rTopSmallModelOpEquiv_inv.{u}⟩

theorem categoricalEquivalences_lTopPresheavesFromModel :
    SSet.categoricalEquivalences lTopPresheavesFromModel.{u} :=
  (SSet.categoricalEquivalences_iff_pre rTopSmallModelOpInv.{u}).1
    categoricalEquivalences_rTopSmallModelOpInv.{u} spaces.{u + 1}

/-- `lTopPresheaves.{u} = Fun(LTop.{u}, spaces.{u + 1})` is presentable in universe `u + 1`. -/
theorem isPresentableQuasicategory_lTopPresheaves :
    IsPresentableQuasicategory.{u + 1, u + 2} lTopPresheaves.{u} :=
  (isPresentableQuasicategory_printedPresheaves rTopSmallModel.{u}).of_categoricalEquivalences
    categoricalEquivalences_lTopPresheavesFromModel.{u}

/-- The transported Yoneda embedding `U(rTopSmallModel.{u}) ⟶ lTopPresheaves.{u}` into
`P_U(RTop) = Fun(LTop.{u}, spaces.{u + 1})`. -/
@[expose] def lTopYoneda :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj rTopSmallModel.{u} ⟶ lTopPresheaves.{u} :=
  printedYonedaEmbedding rTopSmallModel.{u} ≫ lTopPresheavesFromModel.{u}

/-! ### Section 4: Transport of `LocalEquivalences.IsLocal` along categorical equivalences -/

private theorem isEquivalenceEdge_representedEdge_map_iff_of_isFullyFaithful
    {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    {g : C ⟶ D} (hg : SimplicialMap.IsFullyFaithful g)
    (z : C _⦋0⦌) (f : (Δ[1] : SSet.{v}) ⟶ C) :
    IsEquivalenceEdge (LocalEquivalences.representedEdge (g.app (op ⦋0⦌) z) (f ≫ g)) ↔
      IsEquivalenceEdge (LocalEquivalences.representedEdge z f) := by
  have hL : IsEquivalenceEdge (LocalEquivalences.representedEdge z f) ↔
      IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory
        (eEdge (edgeOfSimplicialMap f)) (eVertex C z)) := by
    rw [← LocalEquivalences.isIso_nativePrecomposition_iff_representedEdge,
      isIso_nativePrecomposition_iff_isIso_eHomWhiskerRight]
    unfold eEdge eVertex
    rw [homotopyEnrichmentEdge_raw]
  have hR : IsEquivalenceEdge (LocalEquivalences.representedEdge (g.app (op ⦋0⦌) z) (f ≫ g)) ↔
      IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory
        (eEdge (edgeOfSimplicialMap (f ≫ g))) (eVertex D (g.app (op ⦋0⦌) z))) := by
    rw [← LocalEquivalences.isIso_nativePrecomposition_iff_representedEdge,
      isIso_nativePrecomposition_iff_isIso_eHomWhiskerRight]
    unfold eEdge eVertex
    rw [homotopyEnrichmentEdge_raw]
  rw [hL, hR]
  let e := edgeOfSimplicialMap f
  have hEdge : e.map g = edgeOfSimplicialMap (f ≫ g) := by
    apply Edge.ext
    change g.app (op ⦋1⦌) (SSet.yonedaEquiv f) = SSet.yonedaEquiv (f ≫ g)
    exact (SSet.yonedaEquiv_comp f g).symm
  rw [← hEdge]
  have hSq := preHom_map g e z
  let x₀ := f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let x₁ := f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
  have hIso1 : IsIso (homotopyHomMap g (x := x₀) (y := z) rfl rfl) := by
    have hff : IsIso ((SimplicialMap.homotopyEnrichedFunctor g).map
        (SimplicialMap.homotopyEnrichmentVertex C x₀)
        (SimplicialMap.homotopyEnrichmentVertex C z)) := hg _ _
    rw [homotopyHomMap_normalize]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hff inferInstance
  have hIso2 : IsIso (homotopyHomMap g (x := x₁) (y := z) rfl rfl) := by
    have hff : IsIso ((SimplicialMap.homotopyEnrichedFunctor g).map
        (SimplicialMap.homotopyEnrichmentVertex C x₁)
        (SimplicialMap.homotopyEnrichmentVertex C z)) := hg _ _
    rw [homotopyHomMap_normalize]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hff inferInstance
  constructor
  · intro h
    have hComp : IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory (eEdge e)
        (eVertex C z) ≫ homotopyHomMap g (x := x₀) (y := z) rfl rfl) := by
      rw [hSq]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ hIso2 h
    exact IsIso.of_isIso_comp_right _ (homotopyHomMap g (x := x₀) (y := z) rfl rfl)
  · intro h
    have hComp : IsIso (homotopyHomMap g (x := x₁) (y := z) rfl rfl ≫
        eHomWhiskerRight SimplicialGeometricHomotopyCategory (eEdge (e.map g))
          (eVertex D (g.app (op ⦋0⦌) z))) := by
      rw [← hSq]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ h hIso1
    exact IsIso.of_isIso_comp_left (homotopyHomMap g (x := x₁) (y := z) rfl rfl) _

private theorem isLocal_image_iff_of_categoricalEquivalences
    {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    {g : C ⟶ D} {r : D ⟶ C}
    (hg : SSet.categoricalEquivalences g) (hrg : AreHomotopic (r ≫ g) (𝟙 D))
    (S : Set ((Δ[1] : SSet.{v}) ⟶ C)) (z : D _⦋0⦌) :
    LocalEquivalences.IsLocal ((· ≫ g) '' S) z ↔
      LocalEquivalences.IsLocal S (r.app (op ⦋0⦌) z) := by
  have hff : SimplicialMap.IsFullyFaithful g :=
    ((SimplicialMap.isGeometricEquivalence_iff g).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences g hg)).1
  obtain ⟨iso⟩ := hrg.nonempty_iso_app z
  have hIso : HomotopyCategory.mk (g.app (op ⦋0⦌) (r.app (op ⦋0⦌) z)) ≅ HomotopyCategory.mk z :=
    iso
  rw [← isLocal_iff_of_iso hIso]
  constructor
  · intro h s hs
    exact (isEquivalenceEdge_representedEdge_map_iff_of_isFullyFaithful hff
      (r.app (op ⦋0⦌) z) s).1 (h (s ≫ g) ⟨s, hs, rfl⟩)
  · rintro h _ ⟨s, hs, rfl⟩
    exact (isEquivalenceEdge_representedEdge_map_iff_of_isFullyFaithful hff
      (r.app (op ⦋0⦌) z) s).2 (h s hs)

/-! ### Section 5: The `(u + 1)`-small collection of colimit-cone generators `S` -/

private theorem small_liftLift_local (K₀ : SSet.{u}) :
    FunctorToTypes.Small.{u} ((SSet.uliftFunctor.{u + 2, u + 1}).obj
      ((SSet.uliftFunctor.{u + 1, u}).obj K₀)) :=
  fun _ ↦ small_of_injective (f := fun x ↦ x.down.down)
    (ULift.down_injective.comp ULift.down_injective)

private theorem small_liftLift_succ_local (K₀ : SSet.{u}) :
    FunctorToTypes.Small.{u + 1} ((SSet.uliftFunctor.{u + 2, u + 1}).obj
      ((SSet.uliftFunctor.{u + 1, u}).obj K₀)) :=
  fun d ↦ by
    have := small_liftLift_local K₀ d
    exact Small.mk' ((equivShrink _).trans Equiv.ulift.{u + 1}.symm)

private theorem small_op_local {K : SSet.{u + 2}} (hK : FunctorToTypes.Small.{u} K) :
    FunctorToTypes.Small.{u} K.op :=
  fun d ↦ hK (op (SimplexCategory.rev.obj d.unop))

private def liftLiftShrinkIso_local (K : SSet.{u + 2}) [FunctorToTypes.Small.{u} K] :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj
      ((SSet.uliftFunctor.{u + 1, u}).obj (FunctorToTypes.shrink.{u} K)) ≅ K :=
  NatIso.ofComponents
    (fun d ↦ (Equiv.ulift.trans (Equiv.ulift.trans (equivShrink (K.obj d)).symm)).toIso)
    (by
      intro d e f
      ext x
      exact Equiv.symm_apply_apply (equivShrink (K.obj e)) _)

/-- Every left cone in `U(Cᵒᵖ)` is `liftedOppositeCone` of a right cone in `U(C)`. -/
private def unLiftedOppositeCone {C : SSet.{u + 1}} {K : SSet.{u + 2}}
    (r : simplicialLeftCone K.op ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj C.op) :
    simplicialRightCone K ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj C :=
  SSet.opEquivalence.functor.preimage
    ((oppositeUnderJoinSimplexIso K ⦋0⦌).hom ≫ r ≫ (liftedOppositeIso C).hom)

private theorem liftedOppositeCone_unLiftedOppositeCone {C : SSet.{u + 1}} {K : SSet.{u + 2}}
    (r : simplicialLeftCone K.op ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj C.op) :
    liftedOppositeCone (unLiftedOppositeCone r) = r := by
  let e₀ := oppositeUnderJoinSimplexIso K ⦋0⦌
  unfold liftedOppositeCone unLiftedOppositeCone
  change (e₀.inv ≫ SSet.opEquivalence.functor.map _) ≫ _ = r
  rw [Functor.map_preimage, Iso.inv_hom_id_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Transport a `u`-small right cone `p₀ : K₀▷ ⟶ Y` in an ∞-topos `Y` along `etaleSliceFunctor hY`
and `rTopSmallModelOpInv` to a right cone in `U(rTopSmallModel.{u})`. -/
def lTopSheafConeOfTopos {Y : SSet.{u + 1}} (hY : IsInfinityTopos.{u, u + 1} Y)
    {K₀ : SSet.{u}}
    (p₀ : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj K₀) ⟶ Y) :
    simplicialRightCone ((SSet.uliftFunctor.{u + 2, u + 1}).obj
        ((SSet.uliftFunctor.{u + 1, u}).obj K₀)) ⟶
      (SSet.uliftFunctor.{u + 2, u + 1}).obj rTopSmallModel.{u} :=
  unLiftedOppositeCone
    (oppositeCoconeDiagram (IndAmbient.liftCone.{u + 1, u + 2} p₀) ≫
      etaleSliceFunctor hY ≫ rTopSmallModelOpInv.{u})

theorem liftedOppositeCone_lTopSheafConeOfTopos {Y : SSet.{u + 1}}
    (hY : IsInfinityTopos.{u, u + 1} Y) {K₀ : SSet.{u}}
    (p₀ : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj K₀) ⟶ Y) :
    liftedOppositeCone (lTopSheafConeOfTopos hY p₀) =
      oppositeCoconeDiagram (IndAmbient.liftCone.{u + 1, u + 2} p₀) ≫
        etaleSliceFunctor hY ≫ rTopSmallModelOpInv.{u} :=
  liftedOppositeCone_unLiftedOppositeCone _

/-- The collection of all transported `u`-small colimit cones `χ_Y ∘ p₀` (including the empty cone
`K₀ = ⊥`) in `U(rTopSmallModel.{u})`, ranging over all ∞-topoi `Y` in universe `u`. -/
def lTopSheafDiagrams :
    DiagramCollection ((SSet.uliftFunctor.{u + 2, u + 1}).obj rTopSmallModel.{u}) :=
  { x | ∃ (Y : ToposObj.{u}) (K₀ : SSet.{u})
      (p₀ : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj K₀) ⟶ Y.space),
    IsColimitDiagram p₀ ∧ x = ⟨_, lTopSheafConeOfTopos Y.isTopos p₀⟩ }

/-- `lTopSheafDiagrams.{u}` is `(u + 1)`-small: every diagram in it is the lift of a cone in the
`(u + 1)`-small quasicategory `rTopSmallModel.{u}` indexed by a `u`-small shape `K₀ : SSet.{u}`,
and the type of all such cones lies in `Type (u + 1)`. -/
instance small_lTopSheafDiagrams : Small.{u + 1} lTopSheafDiagrams.{u} := by
  let g : (Σ K₀ : SSet.{u},
      (simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj K₀) ⟶ rTopSmallModel.{u})) →
      Σ K : SSet.{u + 2},
        (simplicialRightCone K ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj rTopSmallModel.{u}) :=
    fun a ↦ ⟨_, IndAmbient.liftCone.{u + 1, u + 2} a.2⟩
  have hSub : lTopSheafDiagrams.{u} ⊆ Set.range g := by
    rintro _ ⟨Y, K₀, p₀, -, rfl⟩
    refine ⟨⟨K₀, IndAmbient.descendCone.{u + 1, u + 2} (lTopSheafConeOfTopos Y.isTopos p₀)⟩, ?_⟩
    dsimp only [g]
    rw [IndAmbient.liftCone_descendCone]
  exact small_subset hSub

private theorem exists_lTopSheafModelGenerators :
    ∃ S : Set ((Δ[1] : SSet.{u + 2}) ⟶ printedPresheaves rTopSmallModel.{u}),
      Small.{u + 1} S ∧ PresentsRelations lTopSheafDiagrams.{u} S :=
  exists_presentsRelations lTopSheafDiagrams.{u} (by
    rintro _ ⟨_, K₀, _, -, rfl⟩
    exact small_liftLift_succ_local K₀)

/-- Chosen `(u + 1)`-small set of colimit-cone comparison arrows
`colim_i y_C(χ_Y U_i) ⟶ y_C(χ_Y U)` in `printedPresheaves rTopSmallModel.{u}`. -/
def lTopSheafModelGenerators :
    Set ((Δ[1] : SSet.{u + 2}) ⟶ printedPresheaves rTopSmallModel.{u}) :=
  exists_lTopSheafModelGenerators.{u}.choose

instance small_lTopSheafModelGenerators : Small.{u + 1} lTopSheafModelGenerators.{u} :=
  exists_lTopSheafModelGenerators.{u}.choose_spec.1

theorem presentsRelations_lTopSheafModelGenerators :
    PresentsRelations lTopSheafDiagrams.{u} lTopSheafModelGenerators.{u} :=
  exists_lTopSheafModelGenerators.{u}.choose_spec.2

/-- The `(u + 1)`-small set `S` of colimit-cone generators
`g : colim_i y(χ_Y U_i) ⟶ y(χ_Y U)` in `lTopPresheaves.{u} = P_U(RTop)` (including empty cones),
obtained by transporting `lTopSheafModelGenerators.{u}` along `lTopPresheavesFromModel.{u}`. -/
def lTopSheafGenerators : Set ((Δ[1] : SSet.{u + 2}) ⟶ lTopPresheaves.{u}) :=
  (· ≫ lTopPresheavesFromModel.{u}) '' lTopSheafModelGenerators.{u}

instance small_lTopSheafGenerators : Small.{u + 1} lTopSheafGenerators.{u} :=
  small_image _ _

/-- Every generator `g ∈ lTopSheafGenerators.{u}` is a canonical cone comparison arrow
`colim_i y(χ_Y U_i) ⟶ y(χ_Y U)` for a `u`-small colimit diagram `p₀` in some ∞-topos `Y`. -/
theorem lTopSheafGenerators_sound {g : (Δ[1] : SSet.{u + 2}) ⟶ lTopPresheaves.{u}}
    (hg : g ∈ lTopSheafGenerators.{u}) :
    ∃ (Y : ToposObj.{u}) (K₀ : SSet.{u})
      (p₀ : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj K₀) ⟶ Y.space),
      IsColimitDiagram p₀ ∧
      ∃ c : simplicialRightCone ((SSet.uliftFunctor.{u + 2, u + 1}).obj
          ((SSet.uliftFunctor.{u + 1, u}).obj K₀)) ⟶ lTopPresheaves.{u},
        IsColimitDiagram c ∧
        IsConeMorphism c (lTopSheafConeOfTopos Y.isTopos p₀ ≫ lTopYoneda.{u}) g := by
  rcases hg with ⟨f, hf, rfl⟩
  obtain ⟨x, hx, c, hc, hm⟩ := presentsRelations_lTopSheafModelGenerators.{u}.sound f hf
  rcases hx with ⟨Y, K₀, p₀, hp₀, rfl⟩
  refine ⟨Y, K₀, p₀, hp₀, c ≫ lTopPresheavesFromModel.{u},
    (isColimitDiagram_comp_iff_of_categoricalEquivalences
      categoricalEquivalences_lTopPresheavesFromModel.{u} c).2 hc, ?_⟩
  have h := hm.comp lTopPresheavesFromModel.{u}
  rwa [Category.assoc] at h

/-- Every `u`-small colimit diagram `p₀` in every ∞-topos `Y` (including empty cones `K₀ = ⊥`)
has a cone comparison generator `g ∈ lTopSheafGenerators.{u}`. -/
theorem lTopSheafGenerators_complete {Y : SSet.{u + 1}} (hY : IsInfinityTopos.{u, u + 1} Y)
    {K₀ : SSet.{u}}
    (p₀ : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj K₀) ⟶ Y)
    (hp₀ : IsColimitDiagram p₀) :
    ∃ g ∈ lTopSheafGenerators.{u},
      ∃ c : simplicialRightCone ((SSet.uliftFunctor.{u + 2, u + 1}).obj
          ((SSet.uliftFunctor.{u + 1, u}).obj K₀)) ⟶ lTopPresheaves.{u},
        IsColimitDiagram c ∧
        IsConeMorphism c (lTopSheafConeOfTopos hY p₀ ≫ lTopYoneda.{u}) g := by
  have hx : (⟨_, lTopSheafConeOfTopos hY p₀⟩ :
      Σ K : SSet.{u + 2}, (simplicialRightCone K ⟶ _)) ∈ lTopSheafDiagrams.{u} :=
    ⟨⟨Y, hY⟩, K₀, p₀, hp₀, rfl⟩
  obtain ⟨f, hf, c, hc, hm⟩ := presentsRelations_lTopSheafModelGenerators.{u}.complete _ hx
  refine ⟨f ≫ lTopPresheavesFromModel.{u}, ⟨f, hf, rfl⟩, c ≫ lTopPresheavesFromModel.{u},
    (isColimitDiagram_comp_iff_of_categoricalEquivalences
      categoricalEquivalences_lTopPresheavesFromModel.{u} c).2 hc, ?_⟩
  have h := hm.comp lTopPresheavesFromModel.{u}
  rwa [Category.assoc] at h

/-- Explicit inclusion of the empty cone (`K₀ = ⊥_ SSet.{u}`): every initial object of an
∞-topos `Y` yields a generator in `lTopSheafGenerators.{u}` forcing sheaves to send `χ_Y(∅)` to
a terminal space. -/
theorem exists_emptyCone_lTopSheafGenerator {Y : SSet.{u + 1}} (hY : IsInfinityTopos.{u, u + 1} Y)
    (p₀ : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj (⊥_ SSet.{u})) ⟶ Y)
    (hp₀ : IsColimitDiagram p₀) :
    ∃ g ∈ lTopSheafGenerators.{u},
      ∃ c : simplicialRightCone ((SSet.uliftFunctor.{u + 2, u + 1}).obj
          ((SSet.uliftFunctor.{u + 1, u}).obj (⊥_ SSet.{u}))) ⟶ lTopPresheaves.{u},
        IsColimitDiagram c ∧
        IsConeMorphism c (lTopSheafConeOfTopos hY p₀ ≫ lTopYoneda.{u}) g :=
  lTopSheafGenerators_complete hY p₀ hp₀

/-! ### Section 6: `S`-locality ↔ `IsLTopSheaf` -/

private theorem functionSpaceVertexEquiv_pre_local {A B D : SSet.{v}} (ψ : A ⟶ B) (F : B ⟶ D) :
    ((pre ψ).app D).app (op ⦋0⦌) (functionSpaceVertexEquiv B D F) =
      functionSpaceVertexEquiv A D (ψ ≫ F) :=
  functionSpaceVertexEquiv_pre ψ F

/-- A presheaf `F` on `LTopᵒᵖ` satisfies `IsLTopSheaf` if and only if its restriction to the
small model `printedPresheaves rTopSmallModel.{u}` is `lTopSheafModelGenerators`-local. -/
theorem isLocal_lTopSheafModelGenerators_iff (F : lTopPresheaves.{u} _⦋0⦌) :
    LocalEquivalences.IsLocal lTopSheafModelGenerators.{u}
        (lTopPresheavesToModel.{u}.app (op ⦋0⦌) F) ↔
      IsLTopSheaf.{u} ((functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm F) := by
  let G : (LTop.{u} : SSet.{u + 2}) ⟶ spaces.{u + 1} :=
    (functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm F
  have hGF : functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1} G = F :=
    Equiv.apply_symm_apply _ F
  let G' : (SSet.uliftFunctor.{u + 2, u + 1}).obj rTopSmallModel.{u}.op ⟶ spaces.{u + 1} :=
    rTopSmallModelOpEquiv.{u} ≫ G
  have hF' : lTopPresheavesToModel.{u}.app (op ⦋0⦌) F =
      functionSpaceVertexEquiv _ _ G' := by
    rw [← hGF]
    exact functionSpaceVertexEquiv_pre_local rTopSmallModelOpEquiv.{u} G
  have hHomG : AreHomotopic (rTopSmallModelOpInv.{u} ≫ G') G := by
    dsimp only [G']
    rw [← Category.assoc]
    have h := areHomotopic_rTopSmallModelOpInv_equiv.{u}.comp_right G
    rwa [Category.id_comp] at h
  have : (printedPresheaves rTopSmallModel.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  constructor
  · intro hLoc Y K hK q hq
    have hKop : FunctorToTypes.Small.{u} K.op := small_op_local hK
    let K₀ := FunctorToTypes.shrink.{u} K.op
    let K' := (SSet.uliftFunctor.{u + 2, u + 1}).obj ((SSet.uliftFunctor.{u + 1, u}).obj K₀)
    let e : K' ≅ K.op := liftLiftShrinkIso_local K.op
    let e' : K'.op ≅ K := opFunctor.mapIso e ≪≫ opFunctorCompOpFunctorIso.app K
    have hq' := (isLimitDiagram_iff_of_iso e' q).1 hq
    let r : simplicialLeftCone K'.op ⟶ ((SSet.uliftFunctor.{u + 2, u + 1}).obj Y.space).op :=
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ e'.hom) ≫ q
    let e₀ := oppositeUnderJoinSimplexIso K' ⦋0⦌
    let p : simplicialRightCone K' ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj Y.space :=
      SSet.opEquivalence.functor.preimage (e₀.hom ≫ r)
    have hp : oppositeCoconeDiagram p = r := by
      change e₀.inv ≫ SSet.opEquivalence.functor.map (SSet.opEquivalence.functor.preimage (e₀.hom ≫ r)) = r
      rw [Functor.map_preimage, Iso.inv_hom_id_assoc]
    have hpc : IsColimitDiagram p := (isColimitDiagram_iff_isLimitDiagram_opposite p).2 (hp.symm ▸ hq')
    let p₀ := IndAmbient.descendCone.{u + 1, u + 2} p
    have hp₀ : IndAmbient.liftCone.{u + 1, u + 2} p₀ = p := IndAmbient.liftCone_descendCone p
    have hp₀_col : IsColimitDiagram p₀ := (IndAmbient.isColimitDiagram_liftCone_iff p₀).1 (hp₀ ▸ hpc)
    have hmem : (⟨_, lTopSheafConeOfTopos Y.isTopos p₀⟩ :
        Σ K : SSet.{u + 2}, (simplicialRightCone K ⟶ _)) ∈ lTopSheafDiagrams.{u} :=
      ⟨Y, K₀, p₀, hp₀_col, rfl⟩
    obtain ⟨f, hf, c, hc, hm⟩ := presentsRelations_lTopSheafModelGenerators.{u}.complete _ hmem
    have hSec := (hm.sectionSpaceRestriction_iff hc (lTopPresheavesToModel.{u}.app (op ⦋0⦌) F)).2
      (hLoc f hf)
    rw [hF'] at hSec
    have hLim := (PresheafConeComparison.isLimitDiagram_liftedOppositeCone_iff_sectionSpaceRestriction
      (lTopSheafConeOfTopos Y.isTopos p₀) G').2 hSec
    rw [liftedOppositeCone_lTopSheafConeOfTopos, hp₀, hp, Category.assoc, Category.assoc] at hLim
    have hLim' : IsLimitDiagram (r ≫ etaleSliceFunctor Y.isTopos ≫ G) :=
      (isLimitDiagram_iff_of_areHomotopic
        ((hHomG.comp_left (etaleSliceFunctor Y.isTopos)).comp_left r)).1 hLim
    have hEqR : r ≫ etaleSliceFunctor Y.isTopos ≫ G =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ e'.hom) ≫
          (q ≫ etaleSliceFunctor Y.isTopos ≫ G) :=
      Category.assoc _ _ _
    rw [hEqR] at hLim'
    exact (isLimitDiagram_iff_of_iso e' (q ≫ etaleSliceFunctor Y.isTopos ≫ G)).2 hLim'
  · intro hSheaf f hf
    obtain ⟨x, hx, c, hc, hm⟩ := presentsRelations_lTopSheafModelGenerators.{u}.sound f hf
    rcases hx with ⟨Y, K₀, p₀, hp₀, rfl⟩
    have hp : IsColimitDiagram (IndAmbient.liftCone.{u + 1, u + 2} p₀) :=
      (IndAmbient.isColimitDiagram_liftCone_iff p₀).2 hp₀
    have hLim0 : IsLimitDiagram (oppositeCoconeDiagram (IndAmbient.liftCone.{u + 1, u + 2} p₀)) :=
      (isColimitDiagram_iff_isLimitDiagram_opposite _).1 hp
    have hLim1 : IsLimitDiagram
        (oppositeCoconeDiagram (IndAmbient.liftCone.{u + 1, u + 2} p₀) ≫
          etaleSliceFunctor Y.isTopos ≫ G) :=
      @hSheaf Y _ (small_op_local (small_liftLift_local K₀)) _ hLim0
    have hLim2 : IsLimitDiagram (liftedOppositeCone (lTopSheafConeOfTopos Y.isTopos p₀) ≫ G') := by
      rw [liftedOppositeCone_lTopSheafConeOfTopos, Category.assoc, Category.assoc]
      exact (isLimitDiagram_iff_of_areHomotopic
        ((hHomG.comp_left (etaleSliceFunctor Y.isTopos)).comp_left _)).2
          (by simpa only [Category.assoc] using hLim1)
    have hSec := (PresheafConeComparison.isLimitDiagram_liftedOppositeCone_iff_sectionSpaceRestriction
      (lTopSheafConeOfTopos Y.isTopos p₀) G').1 hLim2
    rw [← hF'] at hSec
    exact (hm.sectionSpaceRestriction_iff hc (lTopPresheavesToModel.{u}.app (op ⦋0⦌) F)).1 hSec

/-- **S-locality ↔ `IsLTopSheaf` (toward HTT Lemma 6.3.5.21).** A presheaf `F` in
`lTopPresheaves.{u} = P_U(RTop)` is `lTopSheafGenerators`-local if and only if its underlying
functor `LTop.{u} ⟶ spaces.{u + 1}` satisfies `IsLTopSheaf.{u}`. -/
theorem isLocal_lTopSheafGenerators_iff (F : lTopPresheaves.{u} _⦋0⦌) :
    LocalEquivalences.IsLocal lTopSheafGenerators.{u} F ↔
      IsLTopSheaf.{u} ((functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm F) := by
  have : (printedPresheaves rTopSmallModel.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hComp : lTopPresheavesToModel.{u} ≫ lTopPresheavesFromModel.{u} =
      (pre (rTopSmallModelOpInv.{u} ≫ rTopSmallModelOpEquiv.{u})).app spaces.{u + 1} := by
    apply uncurry_injective
    dsimp only [lTopPresheavesToModel, lTopPresheavesFromModel]
    rw [uncurry_pre_app, ← Category.id_comp ((pre rTopSmallModelOpEquiv.{u}).app spaces.{u + 1}),
      uncurry_pre_app, uncurry_id_eq_ev, ← Category.id_comp ((pre _).app spaces.{u + 1}),
      uncurry_pre_app, uncurry_id_eq_ev, ← Category.assoc, MonoidalCategory.comp_whiskerRight]
  have hId : AreHomotopic (lTopPresheavesToModel.{u} ≫ lTopPresheavesFromModel.{u})
      (𝟙 lTopPresheaves.{u}) := by
    rw [hComp]
    have hPreId : (pre (𝟙 (LTop.{u} : SSet.{u + 2}))).app spaces.{u + 1} = 𝟙 lTopPresheaves.{u} := by
      apply uncurry_injective
      rw [← Category.id_comp ((pre _).app _), uncurry_pre_app, uncurry_id_eq_ev,
        MonoidalCategory.id_whiskerRight, Category.id_comp]
    rw [← hPreId]
    exact PresheafToposCotensors.areHomotopic_pre_app areHomotopic_rTopSmallModelOpInv_equiv.{u}
      spaces.{u + 1}
  exact (isLocal_image_iff_of_categoricalEquivalences
    categoricalEquivalences_lTopPresheavesFromModel.{u} hId
    lTopSheafModelGenerators.{u} F).trans (isLocal_lTopSheafModelGenerators_iff F)

/-- As subcomplexes of `lTopPresheaves.{u} = Fun(LTop.{u}, spaces.{u + 1})`, the full subcategory
of `lTopSheafGenerators`-local presheaves is literally `lTopSheaves.{u}`. -/
theorem localSubcategory_lTopSheafGenerators_eq :
    LocalEquivalences.localSubcategory lTopSheafGenerators.{u} = lTopSheaves.{u} := by
  unfold LocalEquivalences.localSubcategory LocalEquivalences.localObjects
    lTopSheaves sheavesOnLTop
  apply congrArg (fullSubcategory lTopPresheaves.{u})
  funext x
  exact propext (isLocal_lTopSheafGenerators_iff (HomotopyCategory.objEquiv x))

/-! ### Section 7: Accessible reflector `L : P_U(RTop) ⟶ lTopSheaves` and presentability -/

/-- **HTT Lemma 6.3.5.21 (partial — accessible localization).** Applying HTT Proposition 5.5.4.15
(`LocalEquivalences.exists_smallSetLocalization`) to `lTopPresheaves.{u}` and the `(u + 1)`-small
generator set `lTopSheafGenerators.{u}` yields:
- local replacements in `stronglySaturatedClosure lTopSheafGenerators.{u}`;
- presentability of `lTopSheaves.{u}` in universe `u + 1`;
- a reflector `L : lTopPresheaves.{u} ⟶ lTopSheaves.{u}` left adjoint to `lTopSheaves.{u}.ι`
  with coherent unit in `stronglySaturatedClosure lTopSheafGenerators.{u}`;
- accessibility of `lTopSheaves.{u}.ι` (`IsSmallKappaContinuous` for some regular `κ`); and
- exact identification of the arrows inverted by `L` with both `IsLocalEquivalence` and
  `stronglySaturatedClosure lTopSheafGenerators.{u}`. -/
theorem exists_accessibleReflector_lTopSheaves :
    LocalEquivalences.HasLocalReplacements.{u + 2, u + 1} lTopSheafGenerators.{u} ∧
      IsPresentableQuasicategory.{u + 1, u + 2} (lTopSheaves.{u} : SSet.{u + 2}) ∧
      ∃ L : lTopPresheaves.{u} ⟶ (lTopSheaves.{u} : SSet.{u + 2}),
        IsQuasicategoryLeftAdjoint L lTopSheaves.{u}.ι ∧
        (∃ η : AdjunctionUnitTransformation L lTopSheaves.{u}.ι,
          η.IsUnit ∧ ∀ x : lTopPresheaves.{u} _⦋0⦌,
            SSet.yonedaEquiv.symm (η.component x).edge ∈
              stronglySaturatedClosure.{u + 2, u + 1} lTopSheafGenerators.{u}) ∧
        ∃ κ : Cardinal.{u + 1},
          IsSmallKappaContinuous.{u + 2, u + 1, u + 1} lTopSheaves.{u}.ι κ ∧
          ∀ f : (Δ[1] : SSet.{u + 2}) ⟶ lTopPresheaves.{u},
            (LocalEquivalences.IsLocalEquivalence lTopSheafGenerators.{u} f ↔
              f ∈ stronglySaturatedClosure.{u + 2, u + 1} lTopSheafGenerators.{u}) ∧
            (f ∈ stronglySaturatedClosure.{u + 2, u + 1} lTopSheafGenerators.{u} ↔
              IsEquivalenceEdge (f ≫ L)) := by
  have h := LocalEquivalences.exists_smallSetLocalization.{u + 1, 0}
    (B := lTopPresheaves.{u}) (S := lTopSheafGenerators.{u})
    isPresentableQuasicategory_lTopPresheaves.{u}
  rw [localSubcategory_lTopSheafGenerators_eq.{u}] at h
  exact h

/-- `lTopSheaves.{u}` is a `(u + 1)`-presentable ∞-category. -/
theorem isPresentableQuasicategory_lTopSheaves :
    IsPresentableQuasicategory.{u + 1, u + 2} (lTopSheaves.{u} : SSet.{u + 2}) :=
  exists_accessibleReflector_lTopSheaves.{u}.2.1

/-- `lTopSheaves.{u}` is `(u + 1)`-Ind-presentable. -/
theorem isIndPresentableQuasicategory_lTopSheaves :
    IsIndPresentableQuasicategory.{u + 1, 0} (lTopSheaves.{u} : SSet.{u + 2}) :=
  (isPresentableQuasicategory_iff_isIndPresentableQuasicategory _).1
    isPresentableQuasicategory_lTopSheaves.{u}

/-- The accessible reflector `L : lTopPresheaves.{u} ⟶ lTopSheaves.{u}` left adjoint to
`lTopSheaves.{u}.ι`. -/
def lTopSheafReflector : lTopPresheaves.{u} ⟶ (lTopSheaves.{u} : SSet.{u + 2}) :=
  exists_accessibleReflector_lTopSheaves.{u}.2.2.choose

/-- `lTopSheafReflector.{u}` is left adjoint to the full inclusion `lTopSheaves.{u}.ι`. -/
theorem isQuasicategoryLeftAdjoint_lTopSheafReflector :
    IsQuasicategoryLeftAdjoint lTopSheafReflector.{u} lTopSheaves.{u}.ι :=
  exists_accessibleReflector_lTopSheaves.{u}.2.2.choose_spec.1

/-- Coherent adjunction unit for `lTopSheafReflector.{u} ⊣ lTopSheaves.{u}.ι`, with every
component in `stronglySaturatedClosure lTopSheafGenerators.{u}`. -/
theorem exists_unit_lTopSheafReflector :
    ∃ η : AdjunctionUnitTransformation lTopSheafReflector.{u} lTopSheaves.{u}.ι,
      η.IsUnit ∧ ∀ x : lTopPresheaves.{u} _⦋0⦌,
        SSet.yonedaEquiv.symm (η.component x).edge ∈
          stronglySaturatedClosure.{u + 2, u + 1} lTopSheafGenerators.{u} :=
  exists_accessibleReflector_lTopSheaves.{u}.2.2.choose_spec.2.1

/-- The inclusion `lTopSheaves.{u}.ι` is accessible: it preserves `(u + 1)`-small `κ`-filtered
colimits for some regular cardinal `κ : Cardinal.{u + 1}`. -/
theorem exists_kappaContinuous_lTopSheaves_ι :
    ∃ κ : Cardinal.{u + 1},
      IsSmallKappaContinuous.{u + 2, u + 1, u + 1} lTopSheaves.{u}.ι κ := by
  obtain ⟨κ, hκ, -⟩ := exists_accessibleReflector_lTopSheaves.{u}.2.2.choose_spec.2.2
  exact ⟨κ, hκ⟩

/-- An arrow `f` of `lTopPresheaves.{u}` is inverted by `lTopSheafReflector.{u}` if and only if
it lies in `stronglySaturatedClosure lTopSheafGenerators.{u}`. -/
theorem isEquivalenceEdge_comp_lTopSheafReflector_iff
    (f : (Δ[1] : SSet.{u + 2}) ⟶ lTopPresheaves.{u}) :
    IsEquivalenceEdge (f ≫ lTopSheafReflector.{u}) ↔
      f ∈ stronglySaturatedClosure.{u + 2, u + 1} lTopSheafGenerators.{u} := by
  obtain ⟨_, _, hEquiv⟩ := exists_accessibleReflector_lTopSheaves.{u}.2.2.choose_spec.2.2
  exact (hEquiv f).2.symm

/-- An arrow `f` of `lTopPresheaves.{u}` is an `lTopSheafGenerators`-local equivalence if and only
if it is inverted by `lTopSheafReflector.{u}`. -/
theorem isLocalEquivalence_lTopSheafGenerators_iff_isEquivalenceEdge
    (f : (Δ[1] : SSet.{u + 2}) ⟶ lTopPresheaves.{u}) :
    LocalEquivalences.IsLocalEquivalence lTopSheafGenerators.{u} f ↔
      IsEquivalenceEdge (f ≫ lTopSheafReflector.{u}) := by
  obtain ⟨_, _, hEquiv⟩ := exists_accessibleReflector_lTopSheaves.{u}.2.2.choose_spec.2.2
  exact (hEquiv f).1.trans (hEquiv f).2

/-- The transported Yoneda embedding `lTopYoneda.{u}` followed by `lTopPresheavesToModel.{u}` is
homotopic to `printedYonedaEmbedding rTopSmallModel.{u}`. -/
theorem areHomotopic_lTopYoneda_comp_toModel :
    AreHomotopic (lTopYoneda.{u} ≫ lTopPresheavesToModel.{u})
      (printedYonedaEmbedding rTopSmallModel.{u}) := by
  have hComp : lTopPresheavesFromModel.{u} ≫ lTopPresheavesToModel.{u} =
      (pre (rTopSmallModelOpEquiv.{u} ≫ rTopSmallModelOpInv.{u})).app spaces.{u + 1} := by
    apply uncurry_injective
    dsimp only [lTopPresheavesToModel, lTopPresheavesFromModel]
    rw [uncurry_pre_app, ← Category.id_comp ((pre rTopSmallModelOpInv.{u}).app spaces.{u + 1}),
      uncurry_pre_app, uncurry_id_eq_ev, ← Category.id_comp ((pre _).app spaces.{u + 1}),
      uncurry_pre_app, uncurry_id_eq_ev, ← Category.assoc, MonoidalCategory.comp_whiskerRight]
  have hPreId : (pre (𝟙 ((SSet.uliftFunctor.{u + 2, u + 1}).obj rTopSmallModel.{u}.op))).app
      spaces.{u + 1} = 𝟙 (printedPresheaves rTopSmallModel.{u}) := by
    apply uncurry_injective
    rw [← Category.id_comp ((pre _).app _), uncurry_pre_app, uncurry_id_eq_ev,
      MonoidalCategory.id_whiskerRight, Category.id_comp]
  have : (printedPresheaves rTopSmallModel.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have : rTopSmallModel.{u}.op.Quasicategory := quasicategory_op
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj rTopSmallModel.{u}.op).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  have hId : AreHomotopic (lTopPresheavesFromModel.{u} ≫ lTopPresheavesToModel.{u})
      (𝟙 (printedPresheaves rTopSmallModel.{u})) := by
    rw [hComp, ← hPreId]
    exact PresheafToposCotensors.areHomotopic_pre_app areHomotopic_rTopSmallModelOpEquiv_inv.{u}
      spaces.{u + 1}
  rw [lTopYoneda, Category.assoc]
  simpa only [Category.comp_id] using hId.comp_left (printedYonedaEmbedding rTopSmallModel.{u})

end

end HigherToposTheory
