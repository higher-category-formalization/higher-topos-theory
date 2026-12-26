module

public import HigherToposTheory.Chapter7.BandedGerbeSliceDescent
public import HigherToposTheory.Chapter7.EckmannHiltonGroupObjects
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.SphereHomotopyGroups
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter6.TruncationConnectivityDescent
import HigherToposTheory.Chapter7.LowDegreeNonabelianCohomologyDim
-- `import all` is required solely so `(pullbackConstantSliceAtFinalIso ...).hom` reduces
-- definitionally to `pullbackConstantSliceAtFinalHom ...`.
import all HigherToposTheory.Chapter7.BandedGerbeCompatibility

/-!
# Canonical banding of `K(A, n)` and HTT Lemma 7.2.2.24

This module completes [HTT Lemma 7.2.2.24](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=750)
(April 9, 2017, printed pp. 732–733) in full printed generality for every `∞`-topos `X`, every
degree `n = m + 1 ≥ 1` (including `n = 1`), and every abelian group object `A` of `Disc(X)`:

1. **Section 1 (`BasepointAndActionHelpers`)** — lifts `IsMonHom` isomorphisms in `hX` to
   `Grp(Disc(X))`, identifies the homotopy group of the trivial Eilenberg–MacLane object
   `id_t : t ⟶ t` with the terminal commutative group object `𝟙_ (CommGrp (Disc X))`, and
   packages the slice-pullback action and normalization-twist calculations.
2. **Section 2 (`CanonicalGerbeBanding`)** — derives the canonical, unique banding
   `π_{m+1}(K) ≅ K × A` (`canonicalGerbeBandingOfPointIso`) of an `(m + 1)`-Eilenberg–MacLane
   object `u : 1_X ⟶ K` directly from an abelian group object `A : CommGrp(Disc(X))` and a
   basepoint-fibre group isomorphism `iso_u : u^*(π_{m+1} K) ≅ A`, using the slice-level naturality
   of the Proposition 7.2.2.12 equivalence (`BandedGerbeSliceDescent.EMSliceNaturalData`) and the
   canonical group structure on `A` in `CommGrp(Disc(X))` (`EckmannHiltonGroupObjects`).
3. **Section 3 (`Lemma72224`)** — states and proves the exact printed **HTT Lemma 7.2.2.24**
   (`rlp_monomorphisms_bandedGerbePrecomposition_lemma_7_2_2_24` and
   `hasSimplicialHomotopyInverse_bandedGerbePrecomposition_lemma_7_2_2_24`) uniformly for all
   `n = m + 1 ≥ 1`, preserving the explicit fixed banding `bandx` of the target gerbe `x`, with
   no `bandK` and no `PureProp72212Input` hypothesis.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed MorphismProperty
  Opposite SSet
open CartesianMonoidalCategory
open HigherToposTheory.BandedGerbeMappingSpaces
open HigherToposTheory.BandedGerbeCompatibility
open HigherToposTheory.BandedGerbeEMAdapter
open HigherToposTheory.BandedGerbeSliceDescent
open HigherToposTheory.CohomologyProductFunctoriality
open HigherToposTheory.LowDegreeNonabelianCohomologyDim
open HigherToposTheory.PointedGroupEMDefinition
open HigherToposTheory.UndercategoryMappingFiber
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse IsFinal arrowEndpoint arrowVertexOfEdge_eq
    arrowVertexOfEdge_endpoint_zero arrowVertexOfEdge_endpoint_one boundaryLastVertex
    exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod MonObj

universe u

namespace HigherToposTheory.BandedGerbeLemma

noncomputable section

variable {X : SSet.{u + 1}} [X.Quasicategory]

/-! ## Section 1: Basepoint classification, slice-action algebra, and normalization twist -/

section BasepointAndActionHelpers

/-- Lift a monoid-object isomorphism in `hX` between images of `Grp(Disc(X))` objects back to
an isomorphism in `Grp(Disc(X))`. -/
private def liftGrpIsoFromHomotopyCategory (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    (G H : Grp (discreteObjectsCategory X))
    (e : (discreteObjectsInclusion X).obj G.X ≅ (discreteObjectsInclusion X).obj H.X)
    (he : letI : PreservesFiniteProducts (discreteObjectsInclusion X) :=
            preservesFiniteProducts_discreteObjectsInclusion hX.connectivityAmbient.admitsFiniteColimits_op
          letI : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
          letI := (discreteObjectsInclusion X).monObjObj G.X
          letI := (discreteObjectsInclusion X).monObjObj H.X
          IsMonHom e.hom) :
    G ≅ H := by
  let : PreservesFiniteProducts (discreteObjectsInclusion X) :=
    preservesFiniteProducts_discreteObjectsInclusion hX.connectivityAmbient.admitsFiniteColimits_op
  let : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let I := discreteObjectsInclusion X
  let ff := (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty 0 X)).ordinary.some
  have : I.Faithful := ff.faithful
  let eDisc : G.X ≅ H.X := ff.preimageIso e
  have hMap : I.map eDisc.hom = e.hom := ff.map_preimage e.hom
  have hOne : η[G.X] ≫ eDisc.hom = η[H.X] := by
    apply I.map_injective
    have h1 := @IsMonHom.one_hom _ _ _ (I.obj G.X) (I.obj H.X) (I.monObjObj G.X) (I.monObjObj H.X)
      e.hom he
    change (Functor.LaxMonoidal.ε I ≫ I.map η[G.X]) ≫ e.hom = Functor.LaxMonoidal.ε I ≫ I.map η[H.X] at h1
    rw [Functor.map_comp, hMap]
    exact (cancel_epi (Functor.LaxMonoidal.ε I)).1 (by rwa [← Category.assoc])
  have hMul : μ[G.X] ≫ eDisc.hom = (eDisc.hom ⊗ₘ eDisc.hom) ≫ μ[H.X] := by
    apply I.map_injective
    have h1 := @IsMonHom.mul_hom _ _ _ (I.obj G.X) (I.obj H.X) (I.monObjObj G.X) (I.monObjObj H.X)
      e.hom he
    change (Functor.LaxMonoidal.μ I G.X G.X ≫ I.map μ[G.X]) ≫ e.hom =
      (e.hom ⊗ₘ e.hom) ≫ Functor.LaxMonoidal.μ I H.X H.X ≫ I.map μ[H.X] at h1
    rw [Functor.map_comp, Functor.map_comp, hMap]
    apply (cancel_epi (Functor.LaxMonoidal.μ I G.X G.X)).1
    rw [← Category.assoc, h1, ← Functor.LaxMonoidal.μ_natural_assoc, hMap]
  exact Grp.mkIso eDisc hOne hMul

omit [X.Quasicategory] in
/-- Every edge `f : Edge p p'` of `EM_{m+1}(X)` induces a commuting square in `hX` between the
pointing edges `arrowVertexEdge p.val` and `arrowVertexEdge p'.val`. -/
private theorem arrow_square_em {m : ℕ}
    {p p' : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) _⦋0⦌}
    (f : Edge p p') :
    homMk (arrowVertexEdge p.val) ≫
        homMk (f.map ((eilenbergMacLaneObjects X (m + 1)).ι ≫ arrowEndpoint X 1)) =
      homMk (f.map ((eilenbergMacLaneObjects X (m + 1)).ι ≫ arrowEndpoint X 0)) ≫
        homMk (arrowVertexEdge p'.val) := by
  let F : Edge p.val p'.val := f.map (eilenbergMacLaneObjects X (m + 1)).ι
  have h := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge_naturality
    (homMk F)
  simp only [SSet.mapHomotopyCategory_map_homMk] at h
  have hEq (v : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌) :
      arrowVertexEdge v =
        LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge v :=
    SSet.Edge.ext ((arrowVertexEdge_edge_eq v).trans
      (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge_edge_uncurry v).symm)
  rw [hEq, hEq]
  exact h.symm

/-- A `0`-truncation localization morphism whose source is already `0`-truncated is an isomorphism
in the homotopy category. -/
private theorem isIso_of_isLocalizationMorphism_zero {C : SSet.{u + 1}} [C.Quasicategory]
    {a b : C _⦋0⦌} (τ : Edge a b) (ha : IsTruncatedObject 0 a)
    (hτ : IsLocalizationMorphism (truncatedObjectProperty 0 C) (SSet.yonedaEquiv.symm τ.edge)) :
    IsIso (homMk τ) := by
  obtain ⟨hb, hbij⟩ := (isLocalizationMorphism_zero_iff_bijective τ).1 hτ
  let r : HomotopyCategory.mk b ⟶ HomotopyCategory.mk a :=
    (Equiv.ofBijective _ (hbij a ha)).symm (𝟙 (HomotopyCategory.mk a))
  have hr : homMk τ ≫ r = 𝟙 (HomotopyCategory.mk a) :=
    (Equiv.ofBijective _ (hbij a ha)).apply_symm_apply _
  refine ⟨⟨r, hr, (hbij b hb).1 ?_⟩⟩
  change homMk τ ≫ r ≫ homMk τ = homMk τ ≫ 𝟙 _
  rw [← Category.assoc, hr, Category.id_comp, Category.comp_id]

/-- An object in a quasicategory isomorphic in the homotopy category to a final object is final. -/
private theorem isFinal_of_iso {C : SSet.{u + 1}} [C.Quasicategory] {t y : C _⦋0⦌}
    (ht : IsFinal C t) (e : HomotopyCategory.mk y ≅ HomotopyCategory.mk t) :
    IsFinal C y :=
  (isTruncatedObject_neg_two_iff_isFinal y).1
    ((isTruncatedObject_iff_of_iso e (-2)).2 ((isTruncatedObject_neg_two_iff_isFinal t).2 ht))

set_option backward.isDefEq.respectTransparency false in
/-- The trivial Eilenberg–MacLane object `id_t : t ⟶ t` at a final object `t` is classified by the
terminal object `𝟙_ (CommGrp (Disc X))` under `em.F`. -/
private def basepointEMClassifyingIso (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    {m : ℕ}
    {𝒢 : Type (u + 1)} [Category.{u + 1} 𝒢]
    {U : 𝒢 ⥤ discreteObjectsCategory X} [U.Faithful]
    {toGrp : 𝒢 ⥤ Grp (discreteObjectsCategory X)} [toGrp.Full] [toGrp.Faithful]
    {htogrp : toGrp ⋙ Grp.forget (discreteObjectsCategory X) = U}
    (em : PureProp72212Input hX m 𝒢 U toGrp htogrp)
    (embed : CommGrp (discreteObjectsCategory X) ⥤ 𝒢)
    (hembed_toGrp : embed ⋙ toGrp = CommGrp.forget₂Grp (discreteObjectsCategory X))
    {t : X _⦋0⦌} (ht : IsFinal X t) :
    let p₀ : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) _⦋0⦌ :=
      ⟨LeanFormalizations.Quasicategories.arrowVertexOfEdge (Edge.id t),
        (mem_eilenbergMacLaneObjects_iff).2
          ((isEilenbergMacLaneObject_arrowVertexOfEdge_iff_isGerbe (Edge.id t)).2
            ⟨ht, isGerbe_of_isFinal ht (m + 1)⟩)⟩
    (nerveHomotopyEquiv 𝒢).functor.obj
      ((SSet.mapHomotopyCategory em.F).obj (HomotopyCategory.mk p₀)) ≅
      embed.obj (𝟙_ (CommGrp (discreteObjectsCategory X))) := by
  let p₀ : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨LeanFormalizations.Quasicategories.arrowVertexOfEdge (Edge.id t),
      (mem_eilenbergMacLaneObjects_iff).2
        ((isEilenbergMacLaneObject_arrowVertexOfEdge_iff_isGerbe (Edge.id t)).2
          ⟨ht, isGerbe_of_isFinal ht (m + 1)⟩)⟩
  let t₁ := (arrowEndpoint X 1).app (op ⦋0⦌) p₀.val
  have ht₁_eq : t₁ = t := arrowVertexOfEdge_endpoint_one (Edge.id t)
  have ht₁ : IsFinal X t₁ := ht₁_eq.symm ▸ ht
  let : (simplicialOvercategory (SSet.const t₁ : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let piT : SphereHomotopyGroupData hX m t₁ := (nonempty_sphereHomotopyGroupData hX m t₁).some
  let Pid := (nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration
    (arrowVertexEdge p₀.val)).some
  -- `piT.q` is a limit cone on the constant diagram at the final object `t₁`, so its apex is final.
  let q₀ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ X :=
    SSet.const t₁
  have hq₀ : simplicialJoinInr _ _ ≫ q₀ = SSet.const t₁ := SSet.comp_const _ _
  have hlim₀ : IsLimitDiagram q₀ := isLimitDiagram_of_forall_isFinal q₀ (fun _ ↦ by simpa [q₀] using ht₁)
  have hApexIso : HomotopyCategory.mk
      ((simplicialOvercategoryProjection (SSet.const t₁)).app (op ⦋0⦌)
        (cotensorEvaluation piT.q piT.hq (boundaryLastVertex (m + 1)))) ≅
      HomotopyCategory.mk t₁ :=
    eqToIso (congrArg HomotopyCategory.mk (by
      rw [cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
        simplicialOvercategoryProjection_overcategoryVertex])) ≪≫
    limitConeApexIso piT.hq piT.hlim hq₀ hlim₀ ≪≫
    eqToIso (congrArg HomotopyCategory.mk (by
      change SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ SSet.const t₁) = t₁
      rw [SSet.comp_const, SSet.yonedaEquiv_const]))
  have hCotFinal : IsFinal X ((simplicialOvercategoryProjection (SSet.const t₁)).app (op ⦋0⦌)
      (cotensorEvaluation piT.q piT.hq (boundaryLastVertex (m + 1)))) :=
    isFinal_of_iso ht₁ hApexIso
  have htriv₁ : trivialKanFibrations
      (simplicialOvercategoryProjection (SSet.const t₁ : (Δ[0] : SSet.{u + 1}) ⟶ X)) :=
    (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection t₁).1 ht₁
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at htriv₁
  have hEqvT₁ := categoricalEquivalence_of_rlp_monomorphisms htriv₁
  have hCotNegTwo : IsTruncatedObject (-2)
      (cotensorEvaluation piT.q piT.hq (boundaryLastVertex (m + 1))) :=
    (isTruncatedObject_iff_of_categoricalEquivalence hEqvT₁ _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 hCotFinal)
  have hτIso : IsIso (homMk piT.τ) :=
    isIso_of_isLocalizationMorphism_zero piT.τ (hCotNegTwo.mono (by omega)) piT.hτ
  have hPiTNegTwo : IsTruncatedObject (-2) piT.t :=
    (isTruncatedObject_iff_of_iso (asIso (homMk piT.τ)).symm (-2)).2 hCotNegTwo
  have hFibNegTwo : IsTruncatedObject (-2)
      ((simplicialOvercategoryProjection (SSet.const ((arrowEndpoint X 0).app (op ⦋0⦌) p₀.val))).app
        (op ⦋0⦌) (Pid.functor.app (op ⦋0⦌) piT.t)) := by
    let : (simplicialOvercategory
      (SSet.const ((arrowEndpoint X 0).app (op ⦋0⦌) p₀.val) : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    have ht₀ : IsFinal X ((arrowEndpoint X 0).app (op ⦋0⦌) p₀.val) :=
      (arrowVertexOfEdge_endpoint_zero (Edge.id t)).symm ▸ ht
    have htriv₀ : trivialKanFibrations
        (simplicialOvercategoryProjection
          (SSet.const ((arrowEndpoint X 0).app (op ⦋0⦌) p₀.val) : (Δ[0] : SSet.{u + 1}) ⟶ X)) :=
      (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection _).1 ht₀
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at htriv₀
    have hEqvT₀ := categoricalEquivalence_of_rlp_monomorphisms htriv₀
    exact (isTruncatedObject_iff_of_categoricalEquivalence hEqvT₀ _).2
      (isTruncatedObject_functor Pid hPiTNegTwo)
  -- Transfer finality across `em.fiberIso p₀ piT Pid` to `U(H(p₀))`.
  let Gp_obj := (nerveHomotopyEquiv 𝒢).functor.obj
    ((SSet.mapHomotopyCategory em.F).obj (HomotopyCategory.mk p₀))
  let : PreservesFiniteProducts (discreteObjectsInclusion X) :=
    preservesFiniteProducts_discreteObjectsInclusion hX.connectivityAmbient.admitsFiniteColimits_op
  let I := discreteObjectsInclusion X
  have hTermFib : IsTerminal ((slicePullbackFibreFunctor Pid).obj (HomotopyCategory.mk piT.t)) :=
    ((isTruncatedObject_neg_two_iff_isHFinal _).1 hFibNegTwo).isTerminal_homotopyCategory.some
  have hTermI : IsTerminal (I.obj (U.obj Gp_obj)) :=
    IsTerminal.ofIso hTermFib (em.fiberIso p₀ piT Pid).symm
  have hTermU : IsTerminal (U.obj Gp_obj) := by
    let ff := (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty 0 X)).ordinary.some
    exact IsTerminal.ofUniqueHom
      (fun Y ↦ ff.preimage (hTermI.from (I.obj Y)))
      (fun Y f ↦ ff.map_injective (by
        have hm : (SSet.mapHomotopyCategory (fullSubcategory X (truncatedObjectProperty 0 X)).ι).map
            (ff.preimage (hTermI.from (I.obj Y))) = hTermI.from (I.obj Y) :=
          ff.map_preimage _
        rw [hm]
        exact hTermI.hom_ext _ _))
  -- Any group object in `Disc(X)` with terminal carrier is isomorphic in `Grp(Disc(X))` to `𝟙_`.
  let eCarrier : (toGrp.obj Gp_obj).X ≅ 𝟙_ (discreteObjectsCategory X) :=
    eqToIso (Functor.congr_obj htogrp Gp_obj) ≪≫
      IsTerminal.uniqueUpToIso hTermU CartesianMonoidalCategory.isTerminalTensorUnit
  let grpIso : toGrp.obj Gp_obj ≅
      (CommGrp.forget₂Grp (discreteObjectsCategory X)).obj
        (𝟙_ (CommGrp (discreteObjectsCategory X))) :=
    Grp.mkIso eCarrier
      (CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _)
      (CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _)
  let grpIso' : toGrp.obj Gp_obj ≅ toGrp.obj (embed.obj (𝟙_ (CommGrp (discreteObjectsCategory X)))) :=
    grpIso ≪≫ eqToIso (Functor.congr_obj hembed_toGrp.symm (𝟙_ (CommGrp (discreteObjectsCategory X))))
  exact (Functor.FullyFaithful.ofFullyFaithful toGrp).preimageIso grpIso'

set_option backward.isDefEq.respectTransparency false in
/-- Any morphism `f : G ⟶ H` in `𝒢` maps under `U ⋙ discreteObjectsInclusion X` to a monoid
homomorphism (after transporting along `htogrp`). -/
private theorem isMonHom_map_U_of_toGrp (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    {𝒢 : Type (u + 1)} [Category.{u + 1} 𝒢]
    {U : 𝒢 ⥤ discreteObjectsCategory X}
    {toGrp : 𝒢 ⥤ Grp (discreteObjectsCategory X)}
    (htogrp : toGrp ⋙ Grp.forget (discreteObjectsCategory X) = U)
    {G H : 𝒢} (f : G ⟶ H) :
    letI : PreservesFiniteProducts (discreteObjectsInclusion X) :=
      preservesFiniteProducts_discreteObjectsInclusion hX.connectivityAmbient.admitsFiniteColimits_op
    letI : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
    letI : MonObj ((discreteObjectsInclusion X).obj (toGrp.obj G).X) :=
      (discreteObjectsInclusion X).monObjObj (toGrp.obj G).X
    letI : MonObj ((discreteObjectsInclusion X).obj (toGrp.obj H).X) :=
      (discreteObjectsInclusion X).monObjObj (toGrp.obj H).X
    @IsMonHom _ _ _
      ((discreteObjectsInclusion X).obj (toGrp.obj G).X)
      ((discreteObjectsInclusion X).obj (toGrp.obj H).X)
      ((discreteObjectsInclusion X).monObjObj (toGrp.obj G).X)
      ((discreteObjectsInclusion X).monObjObj (toGrp.obj H).X)
      (eqToHom (congrArg (discreteObjectsInclusion X).obj (Functor.congr_obj htogrp G)) ≫
        (discreteObjectsInclusion X).map (U.map f) ≫
        eqToHom (congrArg (discreteObjectsInclusion X).obj (Functor.congr_obj htogrp H).symm)) := by
  let : PreservesFiniteProducts (discreteObjectsInclusion X) :=
    preservesFiniteProducts_discreteObjectsInclusion hX.connectivityAmbient.admitsFiniteColimits_op
  let : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  have hf_eq :
      eqToHom (congrArg (discreteObjectsInclusion X).obj (Functor.congr_obj htogrp G)) ≫
        (discreteObjectsInclusion X).map (U.map f) ≫
        eqToHom (congrArg (discreteObjectsInclusion X).obj (Functor.congr_obj htogrp H).symm) =
      (discreteObjectsInclusion X).map ((Grp.forget (discreteObjectsCategory X)).map (toGrp.map f)) := by
    have h := Functor.congr_hom htogrp f
    have hI := congrArg (discreteObjectsInclusion X).map h
    simp only [Functor.comp_map, Functor.map_comp, eqToHom_map] at hI
    exact hI.symm
  rw [hf_eq]
  exact @isMonHom_map_explicit _ _ _ _ _ _ (discreteObjectsInclusion X) _
    (toGrp.obj G).X (toGrp.obj H).X _ _
    ((Grp.forget (discreteObjectsCategory X)).map (toGrp.map f))
    (toGrp.map f).hom.isMonHom_hom

set_option backward.isDefEq.respectTransparency false in
/-- Given `homMk s ≫ homMk p = homMk (Edge.id K)`, the composite isomorphism
`Ps.functor(Pp.functor v) ≅ v` is a monoid homomorphism in `h(X_{/K})`. -/
private theorem isMonHom_compIso_idIso (hX : IsInfinityTopos.{u, u + 1} X)
    {K K₂ : X _⦋0⦌} {s : Edge K K₂} {p : Edge K₂ K}
    (hsp : homMk s ≫ homMk p = homMk (Edge.id K))
    (Ps : SlicePullback (SSet.const K) (SSet.const K₂) (SSet.yonedaEquiv.symm s.edge))
    (Pp : SlicePullback (SSet.const K₂) (SSet.const K) (SSet.yonedaEquiv.symm p.edge))
    (Pid : SlicePullback (SSet.const K) (SSet.const K) (SSet.yonedaEquiv.symm (Edge.id K).edge))
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const K₂ : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
    (v : (simplicialOvercategory (SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌)
    [MonObj (HomotopyCategory.mk v)] :
    letI : (simplicialOvercategory (SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI : (simplicialOvercategory (SSet.const K₂ : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI : PreservesFiniteProducts (SSet.mapHomotopyCategory Ps.functor) :=
      preservesFiniteProducts_slicePullbackFunctor hX Ps
    letI : PreservesFiniteProducts (SSet.mapHomotopyCategory Pp.functor) :=
      preservesFiniteProducts_slicePullbackFunctor hX Pp
    letI : (SSet.mapHomotopyCategory Ps.functor).Monoidal :=
      Functor.Monoidal.ofChosenFiniteProducts _
    letI : (SSet.mapHomotopyCategory Pp.functor).Monoidal :=
      Functor.Monoidal.ofChosenFiniteProducts _
    letI : MonObj (HomotopyCategory.mk (Pp.functor.app (op ⦋0⦌) v)) :=
      (SSet.mapHomotopyCategory Pp.functor).monObjObj (HomotopyCategory.mk v)
    letI mPsP : MonObj (HomotopyCategory.mk (Ps.functor.app (op ⦋0⦌) (Pp.functor.app (op ⦋0⦌) v))) :=
      (SSet.mapHomotopyCategory Ps.functor).monObjObj (HomotopyCategory.mk (Pp.functor.app (op ⦋0⦌) v))
    let α := (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hsp).some
    @IsMonHom _ _ _
      (HomotopyCategory.mk (Ps.functor.app (op ⦋0⦌) (Pp.functor.app (op ⦋0⦌) v)))
      (HomotopyCategory.mk v) mPsP _
      (((compNatIso α Ps Pp Pid ≪≫ idNatIso Pid).app (HomotopyCategory.mk v)).hom) := by
  let : (simplicialOvercategory (SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const K₂ : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : PreservesFiniteProducts (SSet.mapHomotopyCategory Ps.functor) :=
    preservesFiniteProducts_slicePullbackFunctor hX Ps
  let : PreservesFiniteProducts (SSet.mapHomotopyCategory Pp.functor) :=
    preservesFiniteProducts_slicePullbackFunctor hX Pp
  let : PreservesFiniteProducts (SSet.mapHomotopyCategory Pid.functor) :=
    preservesFiniteProducts_slicePullbackFunctor hX Pid
  let : (SSet.mapHomotopyCategory Ps.functor).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let : (SSet.mapHomotopyCategory Pp.functor).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let mP : MonObj (HomotopyCategory.mk (Pp.functor.app (op ⦋0⦌) v)) :=
    (SSet.mapHomotopyCategory Pp.functor).monObjObj (HomotopyCategory.mk v)
  let mPsP : MonObj (HomotopyCategory.mk (Ps.functor.app (op ⦋0⦌) (Pp.functor.app (op ⦋0⦌) v))) :=
    (SSet.mapHomotopyCategory Ps.functor).monObjObj (HomotopyCategory.mk (Pp.functor.app (op ⦋0⦌) v))
  let mComp : MonObj ((SSet.mapHomotopyCategory Pp.functor ⋙ SSet.mapHomotopyCategory Ps.functor).obj
      (HomotopyCategory.mk v)) :=
    @Functor.monObjObj _ _ _ _ _ _
      (SSet.mapHomotopyCategory Pp.functor ⋙ SSet.mapHomotopyCategory Ps.functor)
      (Functor.Monoidal.ofChosenFiniteProducts _).toLaxMonoidal (HomotopyCategory.mk v) _
  let mId : MonObj ((𝟭 _).obj (HomotopyCategory.mk v)) :=
    @Functor.monObjObj _ _ _ _ _ _ (𝟭 _)
      (Functor.Monoidal.ofChosenFiniteProducts (𝟭 _)).toLaxMonoidal (HomotopyCategory.mk v) _
  let α := (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hsp).some
  have h1 := isMonHom_id_comp_ofChosenFiniteProducts
    (SSet.mapHomotopyCategory Pp.functor) (SSet.mapHomotopyCategory Ps.functor) (HomotopyCategory.mk v)
  have h2 := isMonHom_of_natIso_cartesian (compNatIso α Ps Pp Pid ≪≫ idNatIso Pid)
    (HomotopyCategory.mk v)
  have h3 := isMonHom_id_of_idFunctor_cartesian (HomotopyCategory.mk v)
  have h12 := @isMonHom_comp_explicit _ _ _ _ _ _ mPsP mComp mId _ _ h1 h2
  have h123 := @isMonHom_comp_explicit _ _ _ _ _ _ mPsP mId _ _ _ h12 h3
  have hEq :
      (𝟙 ((SSet.mapHomotopyCategory Ps.functor).obj ((SSet.mapHomotopyCategory Pp.functor).obj (HomotopyCategory.mk v))) ≫
        (compNatIso α Ps Pp Pid ≪≫ idNatIso Pid).hom.app (HomotopyCategory.mk v)) ≫
        𝟙 (HomotopyCategory.mk v) =
      ((compNatIso α Ps Pp Pid ≪≫ idNatIso Pid).app (HomotopyCategory.mk v)).hom := by
    rw [Category.id_comp]
    exact Category.comp_id ((compNatIso α Ps Pp Pid ≪≫ idNatIso Pid).hom.app (HomotopyCategory.mk v))
  dsimp only
  exact hEq ▸ h123

/-- Core algebraic identity for the induced action map `act_K : piK.t ⊗ (K × A) ⟶ piK.t` and its
section `Φ := lift (toUnit _ ≫ η[piK.t]) (𝟙 _) ≫ act_K : K × A ⟶ piK.t`.
Whenever `Pu.fibre(act_K)` satisfies `μ_{Pu} ≫ Pu.fibre(act_K) = (δ₁ ⊗ₘ δ₂) ≫ μ[M] ≫ δ₃` with
`IsMonHom δ₁`, we have `Pu.fibre(Φ) = δ₂ ≫ δ₃`. -/
private theorem fibre_map_unit_section_eq {C D : Type (u + 1)}
    [Category.{u + 1} C] [Category.{u + 1} D]
    [CartesianMonoidalCategory C] [CartesianMonoidalCategory D]
    (F : C ⥤ D) [PreservesFiniteProducts F]
    {X₁ X₂ : C} [MonObj X₁]
    {M : D} [MonObj M]
    (act : X₁ ⊗ X₂ ⟶ X₁)
    (δ₁ : F.obj X₁ ⟶ M) (δ₂ : F.obj X₂ ⟶ M) (δ₃ : M ⟶ F.obj X₁)
    (hδ₁ : letI : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts F
      letI := F.monObjObj X₁
      IsMonHom δ₁)
    (hAct : letI : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts F
      Functor.LaxMonoidal.μ F X₁ X₂ ≫ F.map act = (δ₁ ⊗ₘ δ₂) ≫ μ[M] ≫ δ₃) :
    F.map (lift (toUnit X₂ ≫ η[X₁]) (𝟙 X₂) ≫ act) = δ₂ ≫ δ₃ := by
  let : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts F
  let : MonObj (F.obj X₁) := F.monObjObj X₁
  have hLift : F.map (lift (toUnit X₂ ≫ η[X₁]) (𝟙 X₂)) =
      lift (toUnit (F.obj X₂) ≫ η[F.obj X₁]) (𝟙 (F.obj X₂)) ≫ Functor.LaxMonoidal.μ F X₁ X₂ := by
    have hIso : IsIso (Functor.LaxMonoidal.μ F X₁ X₂) := inferInstance
    have hLim := isLimitOfPreserves F (tensorProductIsBinaryProduct X₁ X₂)
    refine hLim.hom_ext fun j ↦ ?_
    rcases j with ⟨_ | _⟩
    · change F.map (lift (toUnit X₂ ≫ η[X₁]) (𝟙 X₂)) ≫ F.map (fst X₁ X₂) =
        (lift (toUnit (F.obj X₂) ≫ η[F.obj X₁]) (𝟙 (F.obj X₂)) ≫ Functor.LaxMonoidal.μ F X₁ X₂) ≫
          F.map (fst X₁ X₂)
      rw [← Functor.map_comp, lift_fst, Category.assoc, Functor.Monoidal.μ_fst, lift_fst]
      change F.map (toUnit X₂ ≫ η[X₁]) = toUnit (F.obj X₂) ≫ Functor.LaxMonoidal.ε F ≫ F.map η[X₁]
      rw [Functor.map_comp, ← Category.assoc]
      congr 1
      have hTerm := isLimitOfPreserves F (CartesianMonoidalCategory.isTerminalTensorUnit (C := C))
      exact hTerm.hom_ext fun k ↦ k.as.elim
    · change F.map (lift (toUnit X₂ ≫ η[X₁]) (𝟙 X₂)) ≫ F.map (snd X₁ X₂) =
        (lift (toUnit (F.obj X₂) ≫ η[F.obj X₁]) (𝟙 (F.obj X₂)) ≫ Functor.LaxMonoidal.μ F X₁ X₂) ≫
          F.map (snd X₁ X₂)
      rw [← Functor.map_comp, lift_snd, F.map_id, Category.assoc, Functor.Monoidal.μ_snd, lift_snd]
  rw [Functor.map_comp, hLift, Category.assoc, hAct, lift_map_assoc, Category.id_comp,
    Category.assoc, hδ₁.one_hom]
  have h1 : lift (toUnit (F.obj X₂) ≫ η[M]) δ₂ = δ₂ ≫ lift (toUnit M ≫ η[M]) (𝟙 M) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc, lift_fst, ← Category.assoc,
        toUnit_unique (δ₂ ≫ toUnit M) (toUnit (F.obj X₂))]
    · rw [lift_snd, Category.assoc, lift_snd, Category.comp_id]
  have hOneMul : lift (toUnit M ≫ η[M]) (𝟙 M) ≫ μ[M] = 𝟙 M := by
    have h2 : lift (toUnit M ≫ η[M]) (𝟙 M) = (λ_ M).inv ≫ (η[M] ▷ M) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, Category.assoc, whiskerRight_fst, leftUnitor_inv_fst_assoc]
      · rw [lift_snd, Category.assoc, whiskerRight_snd, leftUnitor_inv_snd]
    rw [h2, Category.assoc, MonObj.one_mul, Iso.inv_hom_id]
  rw [h1, Category.assoc, ← Category.assoc (lift _ _), hOneMul, Category.id_comp]

/-- Given a commuting natural isomorphism `θ : F ⋙ G ≅ H` of finite-product-preserving functors
between Cartesian monoidal categories, `θ` respects the binary-product laxators `μ`. -/
private theorem natIso_comp_lax_mu {C D E : Type (u + 1)}
    [Category.{u + 1} C] [Category.{u + 1} D] [Category.{u + 1} E]
    [CartesianMonoidalCategory C] [CartesianMonoidalCategory D] [CartesianMonoidalCategory E]
    (F : C ⥤ D) (G : D ⥤ E) (H : C ⥤ E)
    [PreservesFiniteProducts F] [PreservesFiniteProducts G] [PreservesFiniteProducts H]
    (θ : F ⋙ G ≅ H) (X₁ X₂ : C) :
    letI : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts F
    letI : G.Monoidal := Functor.Monoidal.ofChosenFiniteProducts G
    letI : H.Monoidal := Functor.Monoidal.ofChosenFiniteProducts H
    Functor.LaxMonoidal.μ G (F.obj X₁) (F.obj X₂) ≫ G.map (Functor.LaxMonoidal.μ F X₁ X₂) ≫
        θ.hom.app (X₁ ⊗ X₂) =
      (θ.hom.app X₁ ⊗ₘ θ.hom.app X₂) ≫ Functor.LaxMonoidal.μ H X₁ X₂ := by
  let : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts F
  let : G.Monoidal := Functor.Monoidal.ofChosenFiniteProducts G
  let : H.Monoidal := Functor.Monoidal.ofChosenFiniteProducts H
  have hLim := isLimitOfPreserves H (tensorProductIsBinaryProduct X₁ X₂)
  refine hLim.hom_ext fun j ↦ ?_
  rcases j with ⟨_ | _⟩
  · change (Functor.LaxMonoidal.μ G (F.obj X₁) (F.obj X₂) ≫ G.map (Functor.LaxMonoidal.μ F X₁ X₂) ≫
        θ.hom.app (X₁ ⊗ X₂)) ≫ H.map (fst X₁ X₂) =
      ((θ.hom.app X₁ ⊗ₘ θ.hom.app X₂) ≫ Functor.LaxMonoidal.μ H X₁ X₂) ≫ H.map (fst X₁ X₂)
    rw [Category.assoc, Category.assoc, ← θ.hom.naturality (fst X₁ X₂), Functor.comp_map,
      ← Category.assoc (G.map (Functor.LaxMonoidal.μ F X₁ X₂)), ← G.map_comp,
      Functor.Monoidal.μ_fst, ← Category.assoc, Functor.Monoidal.μ_fst,
      Category.assoc, Functor.Monoidal.μ_fst, tensorHom_fst]
    rfl
  · change (Functor.LaxMonoidal.μ G (F.obj X₁) (F.obj X₂) ≫ G.map (Functor.LaxMonoidal.μ F X₁ X₂) ≫
        θ.hom.app (X₁ ⊗ X₂)) ≫ H.map (snd X₁ X₂) =
      ((θ.hom.app X₁ ⊗ₘ θ.hom.app X₂) ≫ Functor.LaxMonoidal.μ H X₁ X₂) ≫ H.map (snd X₁ X₂)
    rw [Category.assoc, Category.assoc, ← θ.hom.naturality (snd X₁ X₂), Functor.comp_map,
      ← Category.assoc (G.map (Functor.LaxMonoidal.μ F X₁ X₂)), ← G.map_comp,
      Functor.Monoidal.μ_snd, ← Category.assoc, Functor.Monoidal.μ_snd,
      Category.assoc, Functor.Monoidal.μ_snd, tensorHom_snd]
    rfl

/-- Pure-category calculation for the pulled-back action `act_K` under a fibre functor `F`
intertwined with `H` along `θ : G ⋙ F ≅ H`: avoids unfolding large slice-pullback contexts. -/
private theorem fibre_map_act_of_parts {C D E : Type (u + 1)}
    [Category.{u + 1} C] [Category.{u + 1} D] [Category.{u + 1} E]
    [CartesianMonoidalCategory C] [CartesianMonoidalCategory D] [CartesianMonoidalCategory E]
    (G : C ⥤ D) (F : D ⥤ E) (H : C ⥤ E)
    [PreservesFiniteProducts G] [PreservesFiniteProducts F] [PreservesFiniteProducts H]
    (θ : G ⋙ F ≅ H)
    {Y₁ Y₂ Ym : C} {Z₁ Z₂ Zm : D} {M : E}
    (e₁ : G.obj Y₁ ≅ Z₁) (e₂ : G.obj Y₂ ≅ Z₂) (e_m : G.obj Ym ≅ Zm)
    (ψ₁ : H.obj Y₁ ≅ M) (ψ₂ : H.obj Y₂ ≅ M) (ψ_m : H.obj Ym ≅ M)
    (act₂ : Y₁ ⊗ Y₂ ⟶ Ym) (mulM : M ⊗ M ⟶ M)
    (hAct₂ :
      letI : H.Monoidal := Functor.Monoidal.ofChosenFiniteProducts H
      Functor.LaxMonoidal.μ H Y₁ Y₂ ≫ H.map act₂ = (ψ₁.hom ⊗ₘ ψ₂.hom) ≫ mulM ≫ ψ_m.inv) :
    letI : G.Monoidal := Functor.Monoidal.ofChosenFiniteProducts G
    letI : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts F
    Functor.LaxMonoidal.μ F Z₁ Z₂ ≫
      F.map ((e₁.inv ⊗ₘ e₂.inv) ≫ Functor.LaxMonoidal.μ G Y₁ Y₂ ≫ G.map act₂ ≫ e_m.hom) =
    ((F.mapIso e₁.symm ≪≫ θ.app Y₁ ≪≫ ψ₁).hom ⊗ₘ
      (F.mapIso e₂.symm ≪≫ θ.app Y₂ ≪≫ ψ₂).hom) ≫
      mulM ≫
      (ψ_m.symm ≪≫ (θ.app Ym).symm ≪≫ F.mapIso e_m).hom := by
  let : G.Monoidal := Functor.Monoidal.ofChosenFiniteProducts G
  let : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts F
  let : H.Monoidal := Functor.Monoidal.ofChosenFiniteProducts H
  have hNatAct₂ : F.map (G.map act₂) ≫ θ.hom.app Ym = θ.hom.app (Y₁ ⊗ Y₂) ≫ H.map act₂ :=
    θ.hom.naturality act₂
  have hNatAct₂' : F.map (G.map act₂) = θ.hom.app (Y₁ ⊗ Y₂) ≫ H.map act₂ ≫ θ.inv.app Ym := by
    rw [← cancel_mono (θ.hom.app Ym)]
    simpa only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id] using hNatAct₂
  have hMuθ := natIso_comp_lax_mu G F H θ Y₁ Y₂
  calc Functor.LaxMonoidal.μ F Z₁ Z₂ ≫
        F.map ((e₁.inv ⊗ₘ e₂.inv) ≫ Functor.LaxMonoidal.μ G Y₁ Y₂ ≫ G.map act₂ ≫ e_m.hom)
      = (Functor.LaxMonoidal.μ F Z₁ Z₂ ≫ F.map (e₁.inv ⊗ₘ e₂.inv)) ≫
          F.map (Functor.LaxMonoidal.μ G Y₁ Y₂) ≫ F.map (G.map act₂) ≫ F.map e_m.hom := by
            simp only [Functor.map_comp, Category.assoc]
    _ = (F.map e₁.inv ⊗ₘ F.map e₂.inv) ≫
          (Functor.LaxMonoidal.μ F (G.obj Y₁) (G.obj Y₂) ≫ F.map (Functor.LaxMonoidal.μ G Y₁ Y₂) ≫
            θ.hom.app (Y₁ ⊗ Y₂)) ≫
          H.map act₂ ≫ θ.inv.app Ym ≫ F.map e_m.hom := by
            rw [← Functor.LaxMonoidal.μ_natural, hNatAct₂']
            simp only [Category.assoc]
    _ = (F.map e₁.inv ⊗ₘ F.map e₂.inv) ≫
          (θ.hom.app Y₁ ⊗ₘ θ.hom.app Y₂) ≫
          (Functor.LaxMonoidal.μ H Y₁ Y₂ ≫ H.map act₂) ≫
          θ.inv.app Ym ≫ F.map e_m.hom := by
            rw [hMuθ]
            simp only [Category.assoc]
    _ = ((F.map e₁.inv ≫ θ.hom.app Y₁ ≫ ψ₁.hom) ⊗ₘ
          (F.map e₂.inv ≫ θ.hom.app Y₂ ≫ ψ₂.hom)) ≫
          mulM ≫ (ψ_m.inv ≫ θ.inv.app Ym ≫ F.map e_m.hom) := by
            rw [hAct₂]
            simp only [← Category.assoc, tensorHom_comp_tensorHom]
    _ = _ := by
            simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
              Functor.mapIso_hom]

set_option backward.isDefEq.respectTransparency false in
/-- **Normalization twist:** given ANY banding `bandK₀` of an `(m + 1)`-gerbe `K` and a
prescribed basepoint-fibre group isomorphism `iso_u : u^*(π_{m+1} K) ≅ A`, twists `bandK₀` by a
constant-slice automorphism `K × α_A` to obtain a banding `bandK` with `bandK.piData = bandK₀.piData`
whose pullback along `u` equals `iso_u`. -/
private theorem exists_gerbeBanding_twist (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    {m : ℕ} {t K : X _⦋0⦌} (ht : IsFinal X t) {u : Edge t K} (hu_epi : IsEffectiveEpimorphism u)
    {A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌}
    [GrpObj (HomotopyCategory.mk A.val)]
    {qK : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqK : simplicialJoinInr _ _ ≫ qK = coprod.desc (SSet.const K) (SSet.const A.val))
    (hlimK : IsLimitDiagram qK)
    {πK₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK)) K}
    {πK₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK)) A.val}
    (hK₁ : SSet.yonedaEquiv.symm πK₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qK)
    (hK₂ : SSet.yonedaEquiv.symm πK₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qK)
    (bandK₀ : GerbeBanding hX m K A hqK hlimK hK₁ hK₂)
    (Pu : SlicePullback (SSet.const t) (SSet.const K) (SSet.yonedaEquiv.symm u.edge))
    (iso_u : (slicePullbackFibreFunctor Pu).obj (HomotopyCategory.mk bandK₀.piData.t) ≅
      HomotopyCategory.mk A.val)
    (hiso_u :
      letI := bandK₀.piData.cartSlice
      letI := bandK₀.piData.grpObj
      letI : PreservesFiniteProducts (slicePullbackFibreFunctor Pu) :=
        preservesFiniteProducts_slicePullbackFibreFunctor hX ht Pu
      letI : (slicePullbackFibreFunctor Pu).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := (slicePullbackFibreFunctor Pu).monObjObj (HomotopyCategory.mk bandK₀.piData.t)
      IsMonHom iso_u.hom) :
    ∃ bandK : GerbeBanding hX m K A hqK hlimK hK₁ hK₂,
      ∃ hpi : bandK.piData = bandK₀.piData,
        (slicePullbackFibreFunctor Pu).map
          (eqToHom (congrArg (fun d ↦ HomotopyCategory.mk d.t) hpi.symm) ≫ bandK.iso.hom) ≫
          pullbackConstantSliceAtFinalHom Pu πK₁ πK₂ = iso_u.hom := by
  let : (simplicialOvercategory (SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let := bandK₀.piData.cartSlice
  let := bandK₀.piData.grpObj
  let := constantSliceGrpObj hqK hlimK hK₁ hK₂
  let : PreservesFiniteProducts (slicePullbackFibreFunctor Pu) :=
    preservesFiniteProducts_slicePullbackFibreFunctor hX ht Pu
  let : (slicePullbackFibreFunctor Pu).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let : MonObj ((slicePullbackFibreFunctor Pu).obj (HomotopyCategory.mk bandK₀.piData.t)) :=
    (slicePullbackFibreFunctor Pu).monObjObj (HomotopyCategory.mk bandK₀.piData.t)
  let : MonObj ((slicePullbackFibreFunctor Pu).obj (HomotopyCategory.mk (overcategoryVertex πK₁))) :=
    (slicePullbackFibreFunctor Pu).monObjObj (HomotopyCategory.mk (overcategoryVertex πK₁))
  let ePull := pullbackConstantSliceAtFinalIso ht Pu hqK hlimK hK₁ hK₂
  let iso₀ : (slicePullbackFibreFunctor Pu).obj (HomotopyCategory.mk bandK₀.piData.t) ≅
      HomotopyCategory.mk A.val :=
    (slicePullbackFibreFunctor Pu).mapIso bandK₀.iso ≪≫ ePull
  have hiso₀ : IsMonHom iso₀.hom :=
    isMonHom_comp_explicit
      (isMonHom_map_explicit (slicePullbackFibreFunctor Pu) bandK₀.isMonHom)
      (isMonHom_pullbackConstantSliceAtFinalIso hX ht Pu hqK hlimK hK₁ hK₂)
  let α_A : HomotopyCategory.mk A.val ≅ HomotopyCategory.mk A.val := iso₀.symm ≪≫ iso_u
  have hα_A : IsMonHom α_A.hom :=
    isMonHom_comp_explicit (isMonHom_inv_explicit iso₀ hiso₀) hiso_u
  let twist : HomotopyCategory.mk (overcategoryVertex πK₁) ⟶
      HomotopyCategory.mk (overcategoryVertex πK₁) :=
    (constantSliceRepresentableEquiv hqK hlimK hK₁ hK₂
      (HomotopyCategory.mk (overcategoryVertex πK₁))).symm
      (eqToHom (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex πK₁)) ≫
        homMk πK₂ ≫ α_A.hom)
  have hTwistFib : (slicePullbackFibreFunctor Pu).map twist ≫
      pullbackConstantSliceAtFinalHom Pu πK₁ πK₂ =
      pullbackConstantSliceAtFinalHom Pu πK₁ πK₂ ≫ α_A.hom := by
    obtain ⟨etw, hetw⟩ : ∃ etw : Edge (overcategoryVertex πK₁) (overcategoryVertex πK₁),
        homMk etw = twist := exists_edge_of_homotopyCategory_hom twist
    have hRep := constantSliceRepresentableEquiv_apply hqK hlimK hK₁ hK₂
      (HomotopyCategory.mk (overcategoryVertex πK₁)) twist
    rw [Equiv.apply_symm_apply] at hRep
    have hStep : (slicePullbackFibreFunctor Pu).map (homMk etw) ≫
        homMk (Pu.edge (overcategoryVertex πK₁)) =
        homMk (Pu.edge (overcategoryVertex πK₁)) ≫
          (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const K))).map
            (homMk etw) :=
      (Pu.homMk_edge_naturality etw).symm
    unfold pullbackConstantSliceAtFinalHom
    rw [← hetw, ← Category.assoc ((slicePullbackFibreFunctor Pu).map (homMk etw)), hStep,
      Category.assoc, Category.assoc (homMk (Pu.edge (overcategoryVertex πK₁)))]
    refine congrArg (homMk (Pu.edge (overcategoryVertex πK₁)) ≫ ·) ?_
    rw [hetw, ← hRep, Category.assoc]
  have hTwistEq : (slicePullbackFibreFunctor Pu).map twist =
      ePull.hom ≫ α_A.hom ≫ ePull.inv := by
    rw [← cancel_mono ePull.hom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact hTwistFib
  have hTwistFibIso : IsIso ((slicePullbackFibreFunctor Pu).map twist) := by
    rw [hTwistEq]
    infer_instance
  have : IsIso twist :=
    isIso_of_slicePullbackFibreFunctor_effectiveEpimorphism hX ht hu_epi Pu twist hTwistFibIso
  have hTwistFibMon : IsMonHom ((slicePullbackFibreFunctor Pu).map twist) := by
    rw [hTwistEq]
    have hePullMon := isMonHom_pullbackConstantSliceAtFinalIso hX ht Pu hqK hlimK hK₁ hK₂
    exact isMonHom_comp_explicit hePullMon
      (isMonHom_comp_explicit hα_A (isMonHom_inv_explicit ePull hePullMon))
  have hTwistMon : IsMonHom twist :=
    isMonHom_of_slicePullback_effectiveEpimorphism hX ht hu_epi Pu
      (isTruncatedObject_overcategoryVertex_constantSlice hX ht
        ((mem_fullSubcategory_obj_zero _ _).1 A.property) hu_epi hqK hlimK hK₁ hK₂)
      twist hTwistFibMon
  let bandK : GerbeBanding hX m K A hqK hlimK hK₁ hK₂ :=
    { piData := bandK₀.piData
      iso := bandK₀.iso ≪≫ asIso twist
      isMonHom := isMonHom_comp_explicit bandK₀.isMonHom hTwistMon }
  refine ⟨bandK, rfl, ?_⟩
  simp only [eqToHom_refl, Category.id_comp, bandK, Iso.trans_hom, asIso_hom, Functor.map_comp,
    Category.assoc]
  rw [hTwistFib, ← Category.assoc ((slicePullbackFibreFunctor Pu).map bandK₀.iso.hom)]
  change iso₀.hom ≫ (iso₀.inv ≫ iso_u.hom) = iso_u.hom
  rw [← Category.assoc, iso₀.hom_inv_id, Category.id_comp]

omit [X.Quasicategory] in
private theorem arrowVertexEdge_arrowVertexOfEdge_edge {a b : X _⦋0⦌} (e : Edge a b) :
    (arrowVertexEdge (LeanFormalizations.Quasicategories.arrowVertexOfEdge e)).edge = e.edge := by
  rw [arrowVertexEdge_edge_eq, arrowVertexOfEdge_eq]
  have h2 : arrowVertexEquiv X
      (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u + 1})).obj X)
        (curry' (SSet.yonedaEquiv.symm e.edge))) = SSet.yonedaEquiv.symm e.edge := by
    dsimp only [arrowVertexEquiv, Equiv.trans_apply, Equiv.coe_fn_mk]
    rw [Equiv.symm_apply_apply]
    exact uncurry'_curry' _
  rw [h2, Equiv.apply_symm_apply]

omit [X.Quasicategory] in
private theorem arrowVertexOfEdge_arrowVertexEdge (v : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌) :
    LeanFormalizations.Quasicategories.arrowVertexOfEdge (arrowVertexEdge v) = v := by
  rw [arrowVertexOfEdge_eq, arrowVertexEdge_edge_eq, Equiv.symm_apply_apply]
  dsimp only [arrowVertexEquiv, Equiv.trans_apply, Equiv.coe_fn_mk]
  rw [curry'_uncurry', Equiv.apply_symm_apply]

end BasepointAndActionHelpers

/-! ## Section 2: Unconditional derivation and uniqueness of the canonical banding of `K(A, n)` -/

section CanonicalGerbeBanding

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Derivation of the canonical banding of `K(A, n)` from `EMSliceNaturalData` and an abelian
group object `A : CommGrp(Disc(X))`**, uniform in all degrees `n = m + 1 ≥ 1` (including `n = 1`). -/
theorem nonempty_gerbeBanding_of_commGrp (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    {m : ℕ}
    {𝒢 : Type (u + 1)} [Category.{u + 1} 𝒢]
    {U : 𝒢 ⥤ discreteObjectsCategory X} [U.Faithful]
    {toGrp : 𝒢 ⥤ Grp (discreteObjectsCategory X)} [toGrp.Full] [toGrp.Faithful]
    {htogrp : toGrp ⋙ Grp.forget (discreteObjectsCategory X) = U}
    (ems : EMSliceNaturalData hX m 𝒢 U toGrp htogrp)
    (embed : CommGrp (discreteObjectsCategory X) ⥤ 𝒢)
    (hembed_toGrp : embed ⋙ toGrp = CommGrp.forget₂Grp (discreteObjectsCategory X))
    (hembed_U : embed ⋙ U = CommGrp.forget (discreteObjectsCategory X))
    {t K : X _⦋0⦌} (ht : IsFinal X t) (hu : IsGerbe (m + 1) K)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (A_comm : CommGrp (discreteObjectsCategory X))
    (U_A_iso : A_comm.X ≅ HomotopyCategory.mk A)
    {qK : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqK : simplicialJoinInr _ _ ≫ qK = coprod.desc (SSet.const K) (SSet.const A.val))
    (hlimK : IsLimitDiagram qK)
    {πK₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK)) K}
    {πK₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK)) A.val}
    (hK₁ : SSet.yonedaEquiv.symm πK₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qK)
    (hK₂ : SSet.yonedaEquiv.symm πK₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qK)
    (u : Edge t K)
    (piK : SphereHomotopyGroupData hX m K)
    (Pu : SlicePullback (SSet.const t) (SSet.const K) (SSet.yonedaEquiv.symm u.edge))
    (iso_u : (slicePullbackFibreFunctor Pu).obj (HomotopyCategory.mk piK.t) ≅ HomotopyCategory.mk A.val)
    (hiso_u :
      letI := piK.cartSlice
      letI := piK.grpObj
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      letI : PreservesFiniteProducts (slicePullbackFibreFunctor Pu) :=
        preservesFiniteProducts_slicePullbackFibreFunctor hX ht Pu
      letI : (slicePullbackFibreFunctor Pu).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := (slicePullbackFibreFunctor Pu).monObjObj (HomotopyCategory.mk piK.t)
      IsMonHom iso_u.hom) :
    letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
    ∃ bandK : GerbeBanding hX m K A hqK hlimK hK₁ hK₂,
      ∃ hpi : bandK.piData = piK,
        (slicePullbackFibreFunctor Pu).map
          (eqToHom (congrArg (fun d ↦ HomotopyCategory.mk d.t) hpi.symm) ≫ bandK.iso.hom) ≫
          pullbackConstantSliceAtFinalHom Pu πK₁ πK₂ = iso_u.hom := by
  let : PreservesFiniteProducts (discreteObjectsInclusion X) :=
    preservesFiniteProducts_discreteObjectsInclusion hX.connectivityAmbient.admitsFiniteColimits_op
  let : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let I := discreteObjectsInclusion X
  let grpA : GrpObj (HomotopyCategory.mk A.val) := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
  let := grpA
  let em := ems.em
  let H : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}).HomotopyCategory ⥤ 𝒢 :=
    SSet.mapHomotopyCategory em.F ⋙ (nerveHomotopyEquiv 𝒢).functor
  have hH_equiv : H.IsEquivalence :=
    @Functor.isEquivalence_trans _ _ _ _ _ _ _ _
      em.isEquiv.isEquivalence_mapHomotopyCategory (nerveHomotopyEquiv 𝒢).isEquivalence_functor
  have : H.EssSurj := hH_equiv.essSurj
  have : H.Full := hH_equiv.full
  have : H.Faithful := hH_equiv.faithful
  -- Step 1: Work with `p_u := arrowVertexOfEdge u` (with exact endpoints `t` and `K` via casts).
  let p_u : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨LeanFormalizations.Quasicategories.arrowVertexOfEdge u,
      (mem_eilenbergMacLaneObjects_iff).2
        ((isEilenbergMacLaneObject_arrowVertexOfEdge_iff_isGerbe u).2 ⟨ht, hu⟩)⟩
  have hpu_t : (arrowEndpoint X 0).app (op ⦋0⦌) p_u.val = t := arrowVertexOfEdge_endpoint_zero u
  have hpu_K : (arrowEndpoint X 1).app (op ⦋0⦌) p_u.val = K := arrowVertexOfEdge_endpoint_one u
  have hpu_edge : (arrowVertexEdge p_u.val).edge = u.edge :=
    arrowVertexEdge_arrowVertexOfEdge_edge u
  -- Reduce to the case where `t`, `K`, `u` are literally the endpoints/edge of `p_u`.
  suffices hReduced :
      ∀ {t' K' : X _⦋0⦌} (ht' : IsFinal X t') (hu' : IsGerbe (m + 1) K')
        (ht_eq : (arrowEndpoint X 0).app (op ⦋0⦌) p_u.val = t')
        (hK_eq : (arrowEndpoint X 1).app (op ⦋0⦌) p_u.val = K')
        (u' : Edge t' K') (hu_edge : (arrowVertexEdge p_u.val).edge = u'.edge)
        {qK' : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
        (hqK' : simplicialJoinInr _ _ ≫ qK' = coprod.desc (SSet.const K') (SSet.const A.val))
        (hlimK' : IsLimitDiagram qK')
        {πK₁' : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK')) K'}
        {πK₂' : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK')) A.val}
        (hK₁' : SSet.yonedaEquiv.symm πK₁'.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qK')
        (hK₂' : SSet.yonedaEquiv.symm πK₂'.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qK')
        (piK' : SphereHomotopyGroupData hX m K')
        (Pu' : SlicePullback (SSet.const t') (SSet.const K') (SSet.yonedaEquiv.symm u'.edge))
        (iso_u' : (slicePullbackFibreFunctor Pu').obj (HomotopyCategory.mk piK'.t) ≅
          HomotopyCategory.mk A.val)
        (hiso_u' :
          letI := piK'.cartSlice
          letI := piK'.grpObj
          letI : PreservesFiniteProducts (slicePullbackFibreFunctor Pu') :=
            preservesFiniteProducts_slicePullbackFibreFunctor hX ht' Pu'
          letI : (slicePullbackFibreFunctor Pu').Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
          letI := (slicePullbackFibreFunctor Pu').monObjObj (HomotopyCategory.mk piK'.t)
          IsMonHom iso_u'.hom),
        ∃ bandK : GerbeBanding hX m K' A hqK' hlimK' hK₁' hK₂',
          ∃ hpi : bandK.piData = piK',
            (slicePullbackFibreFunctor Pu').map
              (eqToHom (congrArg (fun d ↦ HomotopyCategory.mk d.t) hpi.symm) ≫ bandK.iso.hom) ≫
              pullbackConstantSliceAtFinalHom Pu' πK₁' πK₂' = iso_u'.hom by
    exact hReduced ht hu hpu_t hpu_K u hpu_edge hqK hlimK hK₁ hK₂ piK Pu iso_u hiso_u
  intro t' K' ht' hu' ht_eq hK_eq u' hu_edge qK' hqK' hlimK' πK₁' πK₂' hK₁' hK₂' piK' Pu' iso_u' hiso_u'
  subst ht_eq hK_eq
  cases Edge.ext hu_edge
  -- Now `t' = (arrowEndpoint X 0) p_u.val`, `K' = (arrowEndpoint X 1) p_u.val`, `u' = arrowVertexEdge p_u.val`!
  let tK := (arrowEndpoint X 0).app (op ⦋0⦌) p_u.val
  let K0 := (arrowEndpoint X 1).app (op ⦋0⦌) p_u.val
  let uK := arrowVertexEdge p_u.val
  have huK_epi : IsEffectiveEpimorphism uK := isEffectiveEpimorphism_point_of_isGerbe hX ht' hu' uK
  let : (simplicialOvercategory (SSet.const K0 : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let := piK'.cartSlice
  let := piK'.grpObj
  let : PreservesFiniteProducts (slicePullbackFibreFunctor Pu') :=
    preservesFiniteProducts_slicePullbackFibreFunctor hX ht' Pu'
  let : (slicePullbackFibreFunctor Pu').Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  -- Step 2: Classify `p_u` by `embed.obj A_comm` in `𝒢` using `em.fiberIso p_u piK' Pu'` and `iso_u'`.
  let : GrpObj (I.obj A_comm.X) := I.grpObjObj
  let isoA_hX : I.obj A_comm.X ≅ HomotopyCategory.mk A.val := I.mapIso U_A_iso
  have hisoA_hX : IsMonHom isoA_hX.hom :=
    isMonHom_grpObjOfIso isoA_hX
  let e_u_total : I.obj (toGrp.obj (H.obj (HomotopyCategory.mk p_u))).X ≅ I.obj A_comm.X :=
    eqToIso (congrArg I.obj (Functor.congr_obj htogrp (H.obj (HomotopyCategory.mk p_u)))) ≪≫
      em.fiberIso p_u piK' Pu' ≪≫ iso_u' ≪≫ isoA_hX.symm
  have he_u_total :
      letI := I.monObjObj (toGrp.obj (H.obj (HomotopyCategory.mk p_u))).X
      letI := I.monObjObj A_comm.X
      IsMonHom e_u_total.hom := by
    have h1 := em.fiberIso_isMonHom p_u piK' Pu'
    have h2 := hiso_u'
    have h3 : IsMonHom isoA_hX.inv := isMonHom_inv_explicit isoA_hX hisoA_hX
    have h12 := @isMonHom_comp_explicit _ _ _ _ _ _
      (I.monObjObj (toGrp.obj (H.obj (HomotopyCategory.mk p_u))).X)
      ((slicePullbackFibreFunctor Pu').monObjObj (HomotopyCategory.mk piK'.t))
      _ _ _ h1 h2
    have h123 := @isMonHom_comp_explicit _ _ _ _ _ _
      (I.monObjObj (toGrp.obj (H.obj (HomotopyCategory.mk p_u))).X) _ (I.monObjObj A_comm.X)
      _ _ h12 h3
    have hEq :
        ((eqToHom (congrArg I.obj (Functor.congr_obj htogrp (H.obj (HomotopyCategory.mk p_u)))) ≫
            (em.fiberIso p_u piK' Pu').hom) ≫ iso_u'.hom) ≫ isoA_hX.inv =
          e_u_total.hom := by
      dsimp only [e_u_total]
      simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Category.assoc]
    exact hEq ▸ h123
  let grp_u : toGrp.obj (H.obj (HomotopyCategory.mk p_u)) ≅ toGrp.obj (embed.obj A_comm) :=
    liftGrpIsoFromHomotopyCategory hX (toGrp.obj (H.obj (HomotopyCategory.mk p_u))) A_comm.toGrp
      e_u_total he_u_total ≪≫ eqToIso (Functor.congr_obj hembed_toGrp.symm A_comm)
  let class_u : H.obj (HomotopyCategory.mk p_u) ≅ embed.obj A_comm :=
    (Functor.FullyFaithful.ofFullyFaithful toGrp).preimageIso grp_u
  -- Step 3: Basepoint `p₀` (`id_{tK}`) classified by `embed.obj (𝟙_ (CommGrp (Disc X)))`,
  -- and product object `p₂` classified by `embed.obj (A_comm ⊗ A_comm)`.
  let p₀ : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨LeanFormalizations.Quasicategories.arrowVertexOfEdge (Edge.id tK),
      (mem_eilenbergMacLaneObjects_iff).2
        ((isEilenbergMacLaneObject_arrowVertexOfEdge_iff_isGerbe (Edge.id tK)).2
          ⟨ht', isGerbe_of_isFinal ht' (m + 1)⟩)⟩
  let class_0 : H.obj (HomotopyCategory.mk p₀) ≅
      embed.obj (𝟙_ (CommGrp (discreteObjectsCategory X))) :=
    basepointEMClassifyingIso hX em embed hembed_toGrp ht'
  let p₂_obj := H.objPreimage (embed.obj (A_comm ⊗ A_comm))
  let p₂ : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) _⦋0⦌ :=
    HomotopyCategory.objEquiv p₂_obj
  let class_2 : H.obj (HomotopyCategory.mk p₂) ≅ embed.obj (A_comm ⊗ A_comm) :=
    H.mapIso (eqToIso (HomotopyCategory.objEquiv.symm_apply_apply p₂_obj)) ≪≫
      H.objObjPreimageIso (embed.obj (A_comm ⊗ A_comm))
  let t₂ := (arrowEndpoint X 0).app (op ⦋0⦌) p₂.val
  let K₂ := (arrowEndpoint X 1).app (op ⦋0⦌) p₂.val
  let u₂ := arrowVertexEdge p₂.val
  have ht₂ : IsFinal X t₂ :=
    pointedObjects_source_isFinal ⟨p₂.val, eilenbergMacLaneObjects_le_pointedObjects (m + 1) _ p₂.property⟩
  have hu₂_gerbe : IsGerbe (m + 1) K₂ :=
    ((isEilenbergMacLaneObject_arrowVertexOfEdge_iff_isGerbe u₂).1
      (by
        have hp₂ : IsEilenbergMacLaneObject (m + 1) p₂.val :=
          (mem_eilenbergMacLaneObjects_iff).1 p₂.property
        rwa [arrowVertexOfEdge_arrowVertexEdge p₂.val])).2
  have hu₂_epi : IsEffectiveEpimorphism u₂ := isEffectiveEpimorphism_point_of_isGerbe hX ht₂ hu₂_gerbe u₂
  let : (simplicialOvercategory (SSet.const K₂ : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let piK₂ : SphereHomotopyGroupData hX m K₂ := (nonempty_sphereHomotopyGroupData hX m K₂).some
  let := piK₂.cartSlice
  let := piK₂.grpObj
  let Pu₂ := (nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration u₂).some
  let : PreservesFiniteProducts (slicePullbackFibreFunctor Pu₂) :=
    preservesFiniteProducts_slicePullbackFibreFunctor hX ht₂ Pu₂
  let : (slicePullbackFibreFunctor Pu₂).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  -- Step 4: Lift the 6 structure morphisms of `commGrpGrpObj A_comm` to edges in `EM_{m+1}(X)`.
  let grpA_comm : GrpObj A_comm := commGrpGrpObj A_comm
  let s₁_A : A_comm ⟶ A_comm ⊗ A_comm := lift (𝟙 A_comm) (toUnit A_comm ≫ η[A_comm])
  have hs₁_fst : s₁_A ≫ fst A_comm A_comm = 𝟙 A_comm := lift_fst _ _
  have hs₁_snd : s₁_A ≫ snd A_comm A_comm = toUnit A_comm ≫ η[A_comm] := lift_snd _ _
  have hs₁_mul : s₁_A ≫ μ[A_comm] = 𝟙 A_comm := by
    have h1 : s₁_A = (ρ_ A_comm).inv ≫ (A_comm ◁ η[A_comm]) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, Category.assoc, whiskerLeft_fst, rightUnitor_inv_fst]
      · rw [lift_snd, Category.assoc, whiskerLeft_snd, rightUnitor_inv_snd_assoc]
    rw [h1, Category.assoc, MonObj.mul_one, Iso.inv_hom_id]
  let liftEdge {a b : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) _⦋0⦌}
      (g : H.obj (HomotopyCategory.mk a) ⟶ H.obj (HomotopyCategory.mk b)) :
      { f : Edge a b // H.map (homMk f) = g } :=
    let hf := exists_edge_of_homotopyCategory_hom (H.preimage g)
    ⟨hf.choose, by rw [hf.choose_spec, H.map_preimage]⟩
  let f₁_pair := liftEdge (class_2.hom ≫ embed.map (fst A_comm A_comm) ≫ class_u.inv)
  let f₂_pair := liftEdge (class_2.hom ≫ embed.map (snd A_comm A_comm) ≫ class_u.inv)
  let fm_pair := liftEdge (class_2.hom ≫ embed.map μ[A_comm] ≫ class_u.inv)
  let fs_pair := liftEdge (class_u.hom ≫ embed.map s₁_A ≫ class_2.inv)
  let fbang_pair := liftEdge (class_u.hom ≫ embed.map (toUnit A_comm) ≫ class_0.inv)
  let funit_pair := liftEdge (class_0.hom ≫ embed.map η[A_comm] ≫ class_u.inv)
  let f₁ : Edge p₂ p_u := f₁_pair.val
  let f₂ : Edge p₂ p_u := f₂_pair.val
  let f_m : Edge p₂ p_u := fm_pair.val
  let f_s : Edge p_u p₂ := fs_pair.val
  let f_bang : Edge p_u p₀ := fbang_pair.val
  let f_unit : Edge p₀ p_u := funit_pair.val
  -- Homotopy relations in `EM_{m+1}(X)` by faithfulness of `H`.
  have hfs_f₁ : homMk f_s ≫ homMk f₁ = 𝟙 (HomotopyCategory.mk p_u) := by
    apply H.map_injective
    rw [H.map_comp, H.map_id, fs_pair.property, f₁_pair.property]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc (embed.map s₁_A), ← embed.map_comp, hs₁_fst, embed.map_id,
      Category.id_comp, Iso.hom_inv_id]
  have hfs_fm : homMk f_s ≫ homMk f_m = 𝟙 (HomotopyCategory.mk p_u) := by
    apply H.map_injective
    rw [H.map_comp, H.map_id, fs_pair.property, fm_pair.property]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc (embed.map s₁_A), ← embed.map_comp, hs₁_mul, embed.map_id,
      Category.id_comp, Iso.hom_inv_id]
  have hfs_f₂ : homMk f_s ≫ homMk f₂ = homMk f_bang ≫ homMk f_unit := by
    apply H.map_injective
    rw [H.map_comp, H.map_comp, fs_pair.property, f₂_pair.property, fbang_pair.property,
      funit_pair.property]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc (embed.map s₁_A), ← embed.map_comp, hs₁_snd, embed.map_comp,
      Category.assoc]
  -- Project to target edges in `X`.
  let tgt := (eilenbergMacLaneObjects X (m + 1)).ι ≫ arrowEndpoint X 1
  let pr₁ : Edge K₂ K0 := f₁.map tgt
  let pr₂ : Edge K₂ K0 := f₂.map tgt
  let m_K : Edge K₂ K0 := f_m.map tgt
  let s₁ : Edge K0 K₂ := f_s.map tgt
  let t₀ := (arrowEndpoint X 1).app (op ⦋0⦌) p₀.val
  let bang : Edge K0 t₀ := f_bang.map tgt
  let u_unit : Edge t₀ K0 := f_unit.map tgt
  have ht₀_eq : t₀ = tK := arrowVertexOfEdge_endpoint_one (Edge.id tK)
  have ht₀ : IsFinal X t₀ := ht₀_eq.symm ▸ ht'
  have hs₁_pr₁ : homMk s₁ ≫ homMk pr₁ = homMk (Edge.id K0) := by
    have h := congrArg (SSet.mapHomotopyCategory tgt).map hfs_f₁
    rw [Functor.map_comp, (SSet.mapHomotopyCategory tgt).map_id] at h
    exact h.trans (HomotopyCategory.homMk_id K0).symm
  have hs₁_mK : homMk s₁ ≫ homMk m_K = homMk (Edge.id K0) := by
    have h := congrArg (SSet.mapHomotopyCategory tgt).map hfs_fm
    rw [Functor.map_comp, (SSet.mapHomotopyCategory tgt).map_id] at h
    exact h.trans (HomotopyCategory.homMk_id K0).symm
  have hs₁_pr₂ : homMk s₁ ≫ homMk pr₂ = homMk bang ≫ homMk u_unit := by
    have h := congrArg (SSet.mapHomotopyCategory tgt).map hfs_f₂
    rw [Functor.map_comp, Functor.map_comp] at h
    exact h
  -- Step 5: Slice pullbacks and `ems.sliceNaturality` on `f₁, f₂, f_m`.
  let : (simplicialOvercategory (SSet.const t₀ : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : HasFiniteProducts
      (simplicialOvercategory (SSet.const t₀ : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory :=
    (isInfinityTopos_simplicialOvercategory hX t₀).hasFiniteProducts_homotopyCategory
  let cartT₀ : CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const t₀ : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  let P₁ := (nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration pr₁).some
  let P₂ := (nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration pr₂).some
  let Pm := (nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration m_K).some
  let Ps := (nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration s₁).some
  let Pbang := (nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration bang).some
  let Pu_unit := (nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration u_unit).some
  let PidK := (nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration (Edge.id K0)).some
  let : PreservesFiniteProducts (SSet.mapHomotopyCategory P₁.functor) :=
    preservesFiniteProducts_slicePullbackFunctor hX P₁
  let : PreservesFiniteProducts (SSet.mapHomotopyCategory P₂.functor) :=
    preservesFiniteProducts_slicePullbackFunctor hX P₂
  let : PreservesFiniteProducts (SSet.mapHomotopyCategory Pm.functor) :=
    preservesFiniteProducts_slicePullbackFunctor hX Pm
  let : PreservesFiniteProducts (SSet.mapHomotopyCategory Ps.functor) :=
    preservesFiniteProducts_slicePullbackFunctor hX Ps
  let : PreservesFiniteProducts (SSet.mapHomotopyCategory Pbang.functor) :=
    preservesFiniteProducts_slicePullbackFunctor hX Pbang
  let : PreservesFiniteProducts (SSet.mapHomotopyCategory Pu_unit.functor) :=
    preservesFiniteProducts_slicePullbackFunctor hX Pu_unit
  let : PreservesFiniteProducts (SSet.mapHomotopyCategory PidK.functor) :=
    preservesFiniteProducts_slicePullbackFunctor hX PidK
  let : (SSet.mapHomotopyCategory P₁.functor).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let : (SSet.mapHomotopyCategory P₂.functor).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let : (SSet.mapHomotopyCategory Pm.functor).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let : (SSet.mapHomotopyCategory Ps.functor).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let : (SSet.mapHomotopyCategory Pbang.functor).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let : (SSet.mapHomotopyCategory Pu_unit.functor).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let : (SSet.mapHomotopyCategory PidK.functor).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  obtain ⟨φ₁, θ₁, hNat₁⟩ := ems.sliceNaturality f₁ piK₂ piK' Pu₂ Pu' P₁
  obtain ⟨φ₂, θ₂, hNat₂⟩ := ems.sliceNaturality f₂ piK₂ piK' Pu₂ Pu' P₂
  obtain ⟨φ_m, θ_m, hNat_m⟩ := ems.sliceNaturality f_m piK₂ piK' Pu₂ Pu' Pm
  -- Build the `IsMonHom` fiber-to-`I(A_comm.X)` comparison isomorphisms `c_u`, `c_2`, `ψ₁`, `ψ₂`, `ψ_m`.
  let c_u : I.obj A_comm.X ≅ (slicePullbackFibreFunctor Pu').obj (HomotopyCategory.mk piK'.t) :=
    eqToIso (congrArg I.obj (Functor.congr_obj hembed_U.symm A_comm)) ≪≫
      I.mapIso (U.mapIso class_u.symm) ≪≫ em.fiberIso p_u piK' Pu'
  let c_2 : I.obj (A_comm.X ⊗ A_comm.X) ≅
      (slicePullbackFibreFunctor Pu₂).obj (HomotopyCategory.mk piK₂.t) :=
    eqToIso (congrArg I.obj (Functor.congr_obj hembed_U.symm (A_comm ⊗ A_comm))) ≪≫
      I.mapIso (U.mapIso class_2.symm) ≪≫ em.fiberIso p₂ piK₂ Pu₂
  have hc_u_mon :
      letI := I.monObjObj A_comm.X
      letI := (slicePullbackFibreFunctor Pu').monObjObj (HomotopyCategory.mk piK'.t)
      IsMonHom c_u.hom := by
    have hU := isMonHom_map_U_of_toGrp hX htogrp class_u.inv
    have hFib := em.fiberIso_isMonHom p_u piK' Pu'
    have hComp := @isMonHom_comp_explicit _ _ _ _ _ _
      (I.monObjObj (toGrp.obj (embed.obj A_comm)).X)
      (I.monObjObj (toGrp.obj (H.obj (HomotopyCategory.mk p_u))).X)
      ((slicePullbackFibreFunctor Pu').monObjObj (HomotopyCategory.mk piK'.t))
      _ _ hU hFib
    have hCast :
        ∀ {G₁ G₂ : Grp (discreteObjectsCategory X)} (hG : G₁ = G₂)
          (g : I.obj G₁.X ⟶ (slicePullbackFibreFunctor Pu').obj (HomotopyCategory.mk piK'.t))
          (hg : @IsMonHom _ _ _ _ _ (I.monObjObj G₁.X)
            ((slicePullbackFibreFunctor Pu').monObjObj (HomotopyCategory.mk piK'.t)) g),
          @IsMonHom _ _ _ _ _ (I.monObjObj G₂.X)
            ((slicePullbackFibreFunctor Pu').monObjObj (HomotopyCategory.mk piK'.t))
            (eqToHom (congrArg (fun G ↦ I.obj G.X) hG.symm) ≫ g) := by
      intro G₁ G₂ hG g hg; subst hG; simpa only [eqToHom_refl, Category.id_comp] using hg
    have hStep := hCast (Functor.congr_obj hembed_toGrp A_comm) _ hComp
    have hEq :
        eqToHom (congrArg (fun G : Grp (discreteObjectsCategory X) ↦ I.obj G.X)
          (Functor.congr_obj hembed_toGrp A_comm).symm) ≫
        (eqToHom (congrArg I.obj (Functor.congr_obj htogrp (embed.obj A_comm))) ≫
          I.map (U.map class_u.inv) ≫
          eqToHom (congrArg I.obj (Functor.congr_obj htogrp (H.obj (HomotopyCategory.mk p_u))).symm)) ≫
        (eqToHom (congrArg I.obj (Functor.congr_obj htogrp (H.obj (HomotopyCategory.mk p_u)))) ≫
          (em.fiberIso p_u piK' Pu').hom) = c_u.hom := by
      dsimp only [c_u]
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, eqToIso.hom,
        Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact hEq ▸ hStep
  have hMap_U_embed (g : A_comm ⊗ A_comm ⟶ A_comm) :
      I.map (U.map (class_2.hom ≫ embed.map g ≫ class_u.inv)) =
      (eqToIso (congrArg I.obj (Functor.congr_obj hembed_U.symm (A_comm ⊗ A_comm))) ≪≫
        I.mapIso (U.mapIso class_2.symm)).inv ≫
      I.map ((CommGrp.forget (discreteObjectsCategory X)).map g) ≫
      (eqToIso (congrArg I.obj (Functor.congr_obj hembed_U.symm A_comm)) ≪≫
        I.mapIso (U.mapIso class_u.symm)).hom := by
    have hUg : U.map (embed.map g) =
        eqToHom (Functor.congr_obj hembed_U (A_comm ⊗ A_comm)) ≫
        (CommGrp.forget (discreteObjectsCategory X)).map g ≫
        eqToHom (Functor.congr_obj hembed_U A_comm).symm :=
      Functor.congr_hom hembed_U g
    simp only [Functor.map_comp, hUg, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
      Functor.mapIso_inv, Functor.mapIso_hom, eqToIso.inv, eqToIso.hom, eqToHom_map, Category.assoc]
  -- Conjugated fibre projections `ψ₁, ψ₂, ψ_m`.
  let ψ₁ : (slicePullbackFibreFunctor Pu₂).obj (HomotopyCategory.mk (P₁.functor.app (op ⦋0⦌) piK'.t)) ≅
      I.obj A_comm.X :=
    θ₁.app (HomotopyCategory.mk piK'.t) ≪≫ c_u.symm
  let ψ₂ : (slicePullbackFibreFunctor Pu₂).obj (HomotopyCategory.mk (P₂.functor.app (op ⦋0⦌) piK'.t)) ≅
      I.obj A_comm.X :=
    θ₂.app (HomotopyCategory.mk piK'.t) ≪≫ c_u.symm
  let ψ_m : (slicePullbackFibreFunctor Pu₂).obj (HomotopyCategory.mk (Pm.functor.app (op ⦋0⦌) piK'.t)) ≅
      I.obj A_comm.X :=
    θ_m.app (HomotopyCategory.mk piK'.t) ≪≫ c_u.symm
  have hψ_mon : ∀ {e_i : Edge K₂ K0}
      (P_i : SlicePullback (SSet.const K₂) (SSet.const K0) (SSet.yonedaEquiv.symm e_i.edge))
      [PreservesFiniteProducts (SSet.mapHomotopyCategory P_i.functor)]
      (θ_i : SSet.mapHomotopyCategory P_i.functor ⋙ slicePullbackFibreFunctor Pu₂ ≅
        slicePullbackFibreFunctor Pu'),
      letI : (SSet.mapHomotopyCategory P_i.functor).Monoidal :=
        Functor.Monoidal.ofChosenFiniteProducts _
      letI mPi : MonObj (HomotopyCategory.mk (P_i.functor.app (op ⦋0⦌) piK'.t)) :=
        (SSet.mapHomotopyCategory P_i.functor).monObjObj (HomotopyCategory.mk piK'.t)
      letI mLHS : MonObj ((slicePullbackFibreFunctor Pu₂).obj
          (HomotopyCategory.mk (P_i.functor.app (op ⦋0⦌) piK'.t))) :=
        @Functor.monObjObj _ _ _ _ _ _ (slicePullbackFibreFunctor Pu₂) _ _ mPi
      @IsMonHom _ _ _ _ _ mLHS (I.monObjObj A_comm.X)
        (θ_i.hom.app (HomotopyCategory.mk piK'.t) ≫ c_u.inv) := by
    intro e_i P_i _ θ_i
    let : (SSet.mapHomotopyCategory P_i.functor).Monoidal :=
      Functor.Monoidal.ofChosenFiniteProducts _
    let : MonObj (HomotopyCategory.mk (P_i.functor.app (op ⦋0⦌) piK'.t)) :=
      (SSet.mapHomotopyCategory P_i.functor).monObjObj (HomotopyCategory.mk piK'.t)
    let mLHS := (slicePullbackFibreFunctor Pu₂).monObjObj
      (HomotopyCategory.mk (P_i.functor.app (op ⦋0⦌) piK'.t))
    let mComp := @Functor.monObjObj _ _ _ _ _ _
      (SSet.mapHomotopyCategory P_i.functor ⋙ slicePullbackFibreFunctor Pu₂)
      (Functor.Monoidal.ofChosenFiniteProducts _).toLaxMonoidal (HomotopyCategory.mk piK'.t) _
    let mPu := (slicePullbackFibreFunctor Pu').monObjObj (HomotopyCategory.mk piK'.t)
    have h1 := isMonHom_id_comp_ofChosenFiniteProducts
      (SSet.mapHomotopyCategory P_i.functor) (slicePullbackFibreFunctor Pu₂) (HomotopyCategory.mk piK'.t)
    have h2 := isMonHom_of_natIso_cartesian θ_i (HomotopyCategory.mk piK'.t)
    have h3 := @isMonHom_inv_explicit _ _ _ _ _ (I.monObjObj A_comm.X) mPu c_u hc_u_mon
    have h12 := @isMonHom_comp_explicit _ _ _ _ _ _ mLHS mComp mPu _ _ h1 h2
    have h123 := @isMonHom_comp_explicit _ _ _ _ _ _ mLHS mPu (I.monObjObj A_comm.X) _ _ h12 h3
    have hEq :
        (𝟙 ((slicePullbackFibreFunctor Pu₂).obj
            ((SSet.mapHomotopyCategory P_i.functor).obj (HomotopyCategory.mk piK'.t))) ≫
          θ_i.hom.app (HomotopyCategory.mk piK'.t)) ≫ c_u.inv =
        θ_i.hom.app (HomotopyCategory.mk piK'.t) ≫ c_u.inv := by
      rw [Category.id_comp]
    exact hEq ▸ h123
  have hψ₁_mon := hψ_mon P₁ θ₁
  have hψ₂_mon := hψ_mon P₂ θ₂
  have hψm_mon := hψ_mon Pm θ_m
  -- Exact fibre equations for `φ₁, φ₂, φ_m`:
  -- `μ_I ≫ c_2.hom ≫ Pu₂.fibre.map φ_i ≫ ψ_i.hom = fst / snd / μ[I A_comm.X]`.
  have hFib_conj : ∀ {e_i : Edge K₂ K0}
      {P_i : SlicePullback (SSet.const K₂) (SSet.const K0) (SSet.yonedaEquiv.symm e_i.edge)}
      {φ_i : HomotopyCategory.mk piK₂.t ⟶ HomotopyCategory.mk (P_i.functor.app (op ⦋0⦌) piK'.t)}
      {θ_i : SSet.mapHomotopyCategory P_i.functor ⋙ slicePullbackFibreFunctor Pu₂ ≅
        slicePullbackFibreFunctor Pu'}
      {f_i : Edge p₂ p_u} {g : A_comm ⊗ A_comm ⟶ A_comm}
      (hf_i : H.map (homMk f_i) = class_2.hom ≫ embed.map g ≫ class_u.inv)
      (hNat_i : (em.fiberIso p₂ piK₂ Pu₂).hom ≫
          (slicePullbackFibreFunctor Pu₂).map φ_i ≫ θ_i.hom.app (HomotopyCategory.mk piK'.t) =
        I.map (U.map (H.map (homMk f_i))) ≫ (em.fiberIso p_u piK' Pu').hom),
      c_2.hom ≫ (slicePullbackFibreFunctor Pu₂).map φ_i ≫
        (θ_i.app (HomotopyCategory.mk piK'.t) ≪≫ c_u.symm).hom =
      I.map ((CommGrp.forget (discreteObjectsCategory X)).map g) := by
    intro e_i P_i φ_i θ_i f_i g hf_i hNat_i
    rw [hf_i, hMap_U_embed g] at hNat_i
    let e2 : I.obj (A_comm.X ⊗ A_comm.X) ≅ I.obj (U.obj (H.obj (HomotopyCategory.mk p₂))) :=
      eqToIso (congrArg I.obj (Functor.congr_obj hembed_U.symm (A_comm ⊗ A_comm))) ≪≫
        I.mapIso (U.mapIso class_2.symm)
    let eu : I.obj A_comm.X ≅ I.obj (U.obj (H.obj (HomotopyCategory.mk p_u))) :=
      eqToIso (congrArg I.obj (Functor.congr_obj hembed_U.symm A_comm)) ≪≫
        I.mapIso (U.mapIso class_u.symm)
    have hcu_inv : c_u.inv = (em.fiberIso p_u piK' Pu').inv ≫ eu.inv := by
      dsimp only [c_u, eu]
      simp only [Iso.trans_inv, Category.assoc]
    have hNat' : (em.fiberIso p₂ piK₂ Pu₂).hom ≫
        (slicePullbackFibreFunctor Pu₂).map φ_i ≫ θ_i.hom.app (HomotopyCategory.mk piK'.t) =
      (e2.inv ≫ I.map ((CommGrp.forget (discreteObjectsCategory X)).map g) ≫ eu.hom) ≫
        (em.fiberIso p_u piK' Pu').hom := hNat_i
    have h1 : e2.hom ≫ ((em.fiberIso p₂ piK₂ Pu₂).hom ≫
        (slicePullbackFibreFunctor Pu₂).map φ_i ≫ θ_i.hom.app (HomotopyCategory.mk piK'.t)) ≫
        c_u.inv =
      I.map ((CommGrp.forget (discreteObjectsCategory X)).map g) := by
      rw [hNat', hcu_inv]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
    dsimp only [c_2]
    dsimp only [e2] at h1
    simpa only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Category.assoc] using h1
  have hFib₁ : Functor.LaxMonoidal.μ I A_comm.X A_comm.X ≫ c_2.hom ≫
      (slicePullbackFibreFunctor Pu₂).map φ₁ ≫ ψ₁.hom = fst (I.obj A_comm.X) (I.obj A_comm.X) := by
    rw [hFib_conj f₁_pair.property hNat₁]
    exact Functor.Monoidal.μ_fst I A_comm.X A_comm.X
  have hFib₂ : Functor.LaxMonoidal.μ I A_comm.X A_comm.X ≫ c_2.hom ≫
      (slicePullbackFibreFunctor Pu₂).map φ₂ ≫ ψ₂.hom = snd (I.obj A_comm.X) (I.obj A_comm.X) := by
    rw [hFib_conj f₂_pair.property hNat₂]
    exact Functor.Monoidal.μ_snd I A_comm.X A_comm.X
  have hFib_m : Functor.LaxMonoidal.μ I A_comm.X A_comm.X ≫ c_2.hom ≫
      (slicePullbackFibreFunctor Pu₂).map φ_m ≫ ψ_m.hom =
      @MonObj.mul _ _ _ (I.obj A_comm.X) (I.monObjObj A_comm.X) := by
    rw [hFib_conj fm_pair.property hNat_m]
    rfl
  -- Step 6: Show `pairMap := lift φ₁ φ₂` is an isomorphism in `h(X_{/K₂})` and compute `Pu₂.fibre(act₂)`.
  let pairMap : HomotopyCategory.mk piK₂.t ⟶
      HomotopyCategory.mk (P₁.functor.app (op ⦋0⦌) piK'.t) ⊗
      HomotopyCategory.mk (P₂.functor.app (op ⦋0⦌) piK'.t) := lift φ₁ φ₂
  let μPu₂ := Functor.LaxMonoidal.μ (slicePullbackFibreFunctor Pu₂)
    (HomotopyCategory.mk (P₁.functor.app (op ⦋0⦌) piK'.t))
    (HomotopyCategory.mk (P₂.functor.app (op ⦋0⦌) piK'.t))
  have hPair_fib :
      (Functor.LaxMonoidal.μ I A_comm.X A_comm.X ≫ c_2.hom) ≫
        (slicePullbackFibreFunctor Pu₂).map pairMap ≫
        (inv μPu₂ ≫ (ψ₁.hom ⊗ₘ ψ₂.hom)) =
      𝟙 (I.obj A_comm.X ⊗ I.obj A_comm.X) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.id_comp, Category.assoc, Category.assoc, Category.assoc, Category.assoc, tensorHom_fst]
      have hfst : inv μPu₂ ≫ fst _ _ =
          (slicePullbackFibreFunctor Pu₂).map
            (fst (HomotopyCategory.mk (P₁.functor.app (op ⦋0⦌) piK'.t))
              (HomotopyCategory.mk (P₂.functor.app (op ⦋0⦌) piK'.t))) := by
        rw [IsIso.inv_comp_eq]
        exact (Functor.Monoidal.μ_fst (slicePullbackFibreFunctor Pu₂) _ _).symm
      rw [← Category.assoc (inv μPu₂), hfst, ← Functor.map_comp_assoc, lift_fst]
      exact hFib₁
    · rw [Category.id_comp, Category.assoc, Category.assoc, Category.assoc, Category.assoc, tensorHom_snd]
      have hsnd : inv μPu₂ ≫ snd _ _ =
          (slicePullbackFibreFunctor Pu₂).map
            (snd (HomotopyCategory.mk (P₁.functor.app (op ⦋0⦌) piK'.t))
              (HomotopyCategory.mk (P₂.functor.app (op ⦋0⦌) piK'.t))) := by
        rw [IsIso.inv_comp_eq]
        exact (Functor.Monoidal.μ_snd (slicePullbackFibreFunctor Pu₂) _ _).symm
      rw [← Category.assoc (inv μPu₂), hsnd, ← Functor.map_comp_assoc, lift_snd]
      exact hFib₂
  have hPair_fib_iso : IsIso ((slicePullbackFibreFunctor Pu₂).map pairMap) := by
    have hL : IsIso (Functor.LaxMonoidal.μ I A_comm.X A_comm.X ≫ c_2.hom) := inferInstance
    have hR : IsIso (inv μPu₂ ≫ (ψ₁.hom ⊗ₘ ψ₂.hom)) := inferInstance
    have hProd : IsIso ((Functor.LaxMonoidal.μ I A_comm.X A_comm.X ≫ c_2.hom) ≫
        (slicePullbackFibreFunctor Pu₂).map pairMap ≫ (inv μPu₂ ≫ (ψ₁.hom ⊗ₘ ψ₂.hom))) := by
      rw [hPair_fib]; infer_instance
    have hMid : IsIso ((slicePullbackFibreFunctor Pu₂).map pairMap ≫ (inv μPu₂ ≫ (ψ₁.hom ⊗ₘ ψ₂.hom))) :=
      IsIso.of_isIso_comp_left (Functor.LaxMonoidal.μ I A_comm.X A_comm.X ≫ c_2.hom) _
    exact IsIso.of_isIso_comp_right _ (inv μPu₂ ≫ (ψ₁.hom ⊗ₘ ψ₂.hom))
  have : IsIso pairMap := by
    obtain ⟨w, hw⟩ : ∃ w : (simplicialOvercategory (SSet.const K₂ : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌,
        HomotopyCategory.mk w =
          HomotopyCategory.mk (P₁.functor.app (op ⦋0⦌) piK'.t) ⊗
          HomotopyCategory.mk (P₂.functor.app (op ⦋0⦌) piK'.t) :=
      ⟨HomotopyCategory.objEquiv _, HomotopyCategory.objEquiv.symm_apply_apply _⟩
    let pairMap' : HomotopyCategory.mk piK₂.t ⟶ HomotopyCategory.mk w := pairMap ≫ eqToHom hw.symm
    have hPair' : IsIso ((slicePullbackFibreFunctor Pu₂).map pairMap') := by
      rw [Functor.map_comp]; infer_instance
    have : IsIso pairMap' :=
      isIso_of_slicePullbackFibreFunctor_effectiveEpimorphism hX ht₂ hu₂_epi Pu₂ pairMap' hPair'
    have hEq : pairMap = pairMap' ≫ eqToHom hw := by
      simp only [pairMap', Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [hEq]; infer_instance
  let act₂ : HomotopyCategory.mk (P₁.functor.app (op ⦋0⦌) piK'.t) ⊗
      HomotopyCategory.mk (P₂.functor.app (op ⦋0⦌) piK'.t) ⟶
      HomotopyCategory.mk (Pm.functor.app (op ⦋0⦌) piK'.t) :=
    (asIso pairMap).inv ≫ φ_m
  have hAct₂_fib : μPu₂ ≫ (slicePullbackFibreFunctor Pu₂).map act₂ =
      (ψ₁.hom ⊗ₘ ψ₂.hom) ≫ @MonObj.mul _ _ _ (I.obj A_comm.X) (I.monObjObj A_comm.X) ≫ ψ_m.inv := by
    have hPairInv : (slicePullbackFibreFunctor Pu₂).map (asIso pairMap).inv =
        inv μPu₂ ≫ (ψ₁.hom ⊗ₘ ψ₂.hom) ≫ (Functor.LaxMonoidal.μ I A_comm.X A_comm.X ≫ c_2.hom) := by
      apply (cancel_epi ((slicePullbackFibreFunctor Pu₂).map pairMap)).1
      rw [← Functor.map_comp]
      change (slicePullbackFibreFunctor Pu₂).map ((asIso pairMap).hom ≫ (asIso pairMap).inv) = _
      rw [Iso.hom_inv_id, (slicePullbackFibreFunctor Pu₂).map_id]
      apply (cancel_epi (Functor.LaxMonoidal.μ I A_comm.X A_comm.X ≫ c_2.hom)).1
      calc (Functor.LaxMonoidal.μ I A_comm.X A_comm.X ≫ c_2.hom) ≫ 𝟙 _
          = Functor.LaxMonoidal.μ I A_comm.X A_comm.X ≫ c_2.hom := Category.comp_id _
        _ = ((Functor.LaxMonoidal.μ I A_comm.X A_comm.X ≫ c_2.hom) ≫
              (slicePullbackFibreFunctor Pu₂).map pairMap ≫ (inv μPu₂ ≫ (ψ₁.hom ⊗ₘ ψ₂.hom))) ≫
              (Functor.LaxMonoidal.μ I A_comm.X A_comm.X ≫ c_2.hom) := by rw [hPair_fib, Category.id_comp]
        _ = (Functor.LaxMonoidal.μ I A_comm.X A_comm.X ≫ c_2.hom) ≫
            (slicePullbackFibreFunctor Pu₂).map pairMap ≫
            inv μPu₂ ≫ (ψ₁.hom ⊗ₘ ψ₂.hom) ≫
            (Functor.LaxMonoidal.μ I A_comm.X A_comm.X ≫ c_2.hom) := by simp only [Category.assoc]
    dsimp only [act₂]
    rw [Functor.map_comp, hPairInv, Category.assoc, IsIso.hom_inv_id_assoc]
    have hFib_m' : (Functor.LaxMonoidal.μ I A_comm.X A_comm.X ≫ c_2.hom) ≫
        (slicePullbackFibreFunctor Pu₂).map φ_m =
        @MonObj.mul _ _ _ (I.obj A_comm.X) (I.monObjObj A_comm.X) ≫ ψ_m.inv := by
      rw [← cancel_mono ψ_m.hom, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
      exact hFib_m
    simpa only [Category.assoc] using congrArg ((ψ₁.hom ⊗ₘ ψ₂.hom) ≫ ·) hFib_m'
  -- Step 7: Build the three `IsMonHom` slice isomorphisms `e₁, e_m, e₂` over `K0`.
  let α₁ := (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hs₁_pr₁).some
  let α_m := (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hs₁_mK).some
  let e₁ : HomotopyCategory.mk (Ps.functor.app (op ⦋0⦌) (P₁.functor.app (op ⦋0⦌) piK'.t)) ≅
      HomotopyCategory.mk piK'.t :=
    (compNatIso α₁ Ps P₁ PidK ≪≫ idNatIso PidK).app (HomotopyCategory.mk piK'.t)
  let e_m : HomotopyCategory.mk (Ps.functor.app (op ⦋0⦌) (Pm.functor.app (op ⦋0⦌) piK'.t)) ≅
      HomotopyCategory.mk piK'.t :=
    (compNatIso α_m Ps Pm PidK ≪≫ idNatIso PidK).app (HomotopyCategory.mk piK'.t)
  have he₁_mon := isMonHom_compIso_idIso hX hs₁_pr₁ Ps P₁ PidK piK'.t
  have hem_mon := isMonHom_compIso_idIso hX hs₁_mK Ps Pm PidK piK'.t
  -- Construct `e₂ : Ps.functor(P₂.functor piK'.t) ≅ overcategoryVertex πK₁'` via `Pbang.functor(Pu_unit.functor piK'.t)`.
  let hd2 := exists_edge_of_homotopyCategory_hom (homMk s₁ ≫ homMk pr₂)
  let d₂ : Edge K0 K0 := hd2.choose
  have hd2_1 : homMk s₁ ≫ homMk pr₂ = homMk d₂ := hd2.choose_spec.symm
  have hd2_2 : homMk bang ≫ homMk u_unit = homMk d₂ := hs₁_pr₂.symm.trans hd2_1
  let α₂ := (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hd2_1).some
  let β₂ := (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hd2_2).some
  let Pd₂ := (nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration d₂).some
  let : PreservesFiniteProducts (SSet.mapHomotopyCategory Pd₂.functor) :=
    preservesFiniteProducts_slicePullbackFunctor hX Pd₂
  let : (SSet.mapHomotopyCategory Pd₂.functor).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  -- Compare `Pu_unit.fibre` with `Pu'.fibre` via `f_unit`'s commuting square (`homMk u_unit = homMk e_t₀ ≫ homMk uK`).
  let e_t_unit : Edge t₀ tK :=
    (f_unit.map ((eilenbergMacLaneObjects X (m + 1)).ι ≫ arrowEndpoint X 0)).ofEq
      (by
        have h0 : (arrowEndpoint X 0).app (op ⦋0⦌) p₀.val = tK := arrowVertexOfEdge_endpoint_zero (Edge.id tK)
        exact h0.trans ht₀_eq.symm)
      rfl
  have he_t_unit_iso : IsIso (homMk e_t_unit) := by
    obtain ⟨h0⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 ht₀)).isTerminal_homotopyCategory
    obtain ⟨h1⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 ht')).isTerminal_homotopyCategory
    exact ⟨⟨h0.from _, h0.hom_ext _ _, h1.hom_ext _ _⟩⟩
  have hsq_unit : homMk u_unit ≫ homMk (Edge.id K0) = homMk e_t_unit ≫ homMk uK := by
    rw [HomotopyCategory.homMk_id K0, Category.comp_id]
    have hsq := arrow_square_em f_unit
    have h0 : (arrowEndpoint X 0).app (op ⦋0⦌) p₀.val = tK := arrowVertexOfEdge_endpoint_zero (Edge.id tK)
    have hp₀_edge : (arrowVertexEdge p₀.val).edge = (Edge.id tK).edge :=
      arrowVertexEdge_arrowVertexOfEdge_edge (Edge.id tK)
    have key : ∀ {a b : X _⦋0⦌} (ha : a = tK) (hb : b = tK)
        (e0 : Edge a b) (he0 : e0.edge = (Edge.id tK).edge)
        (eu : Edge b K0) (et : Edge a tK)
        (h : homMk e0 ≫ homMk eu = homMk et ≫ homMk uK),
        homMk eu = homMk (et.ofEq (ha.trans hb.symm) rfl) ≫ homMk uK := by
      intro a b ha hb e0 he0 eu et h
      subst ha hb
      cases Edge.ext he0
      rw [HomotopyCategory.homMk_id tK, Category.id_comp] at h
      exact h
    exact key h0 ht₀_eq (arrowVertexEdge p₀.val) hp₀_edge u_unit
      (f_unit.map ((eilenbergMacLaneObjects X (m + 1)).ι ≫ arrowEndpoint X 0)) hsq
  let θ_unit : SSet.mapHomotopyCategory PidK.functor ⋙ slicePullbackFibreFunctor Pu_unit ≅
      slicePullbackFibreFunctor Pu' :=
    slicePullbackFibreSquareNatIso hX he_t_unit_iso hsq_unit Pu_unit Pu' PidK
  let θ_unit_id : slicePullbackFibreFunctor Pu_unit ≅ slicePullbackFibreFunctor Pu' :=
    (Functor.leftUnitor (slicePullbackFibreFunctor Pu_unit)).symm ≪≫
      (Functor.isoWhiskerRight (idNatIso PidK) (slicePullbackFibreFunctor Pu_unit)).symm ≪≫ θ_unit
  let : PreservesFiniteProducts (slicePullbackFibreFunctor Pu_unit) :=
    preservesFiniteProducts_slicePullbackFibreFunctor hX ht₀ Pu_unit
  let : (slicePullbackFibreFunctor Pu_unit).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let eA_unit : HomotopyCategory.mk
      ((simplicialOvercategoryProjection (SSet.const t₀)).app (op ⦋0⦌)
        (Pu_unit.functor.app (op ⦋0⦌) piK'.t)) ≅ HomotopyCategory.mk A.val :=
    θ_unit_id.app (HomotopyCategory.mk piK'.t) ≪≫ iso_u'
  let grpPu_unit : GrpObj ((SSet.mapHomotopyCategory Pu_unit.functor).obj (HomotopyCategory.mk piK'.t)) :=
    (SSet.mapHomotopyCategory Pu_unit.functor).grpObjObj
  let : GrpObj (HomotopyCategory.mk (Pu_unit.functor.app (op ⦋0⦌) piK'.t)) := grpPu_unit
  have heA_unit_mon :
      letI : (SSet.mapHomotopyCategory
        (simplicialOvercategoryProjection (SSet.const t₀ : (Δ[0] : SSet.{u + 1}) ⟶ X))).IsEquivalence :=
        (isCategoricalEquivalence_sliceProjection_of_isFinal ht₀).isEquivalence_mapHomotopyCategory
      letI : PreservesFiniteProducts (SSet.mapHomotopyCategory
        (simplicialOvercategoryProjection (SSet.const t₀ : (Δ[0] : SSet.{u + 1}) ⟶ X))) :=
        inferInstance
      letI : (SSet.mapHomotopyCategory
        (simplicialOvercategoryProjection (SSet.const t₀ : (Δ[0] : SSet.{u + 1}) ⟶ X))).Monoidal :=
        Functor.Monoidal.ofChosenFiniteProducts _
      letI : MonObj (HomotopyCategory.mk ((simplicialOvercategoryProjection (SSet.const t₀)).app
        (op ⦋0⦌) (Pu_unit.functor.app (op ⦋0⦌) piK'.t))) :=
        (SSet.mapHomotopyCategory
          (simplicialOvercategoryProjection (SSet.const t₀ : (Δ[0] : SSet.{u + 1}) ⟶ X))).monObjObj
          (HomotopyCategory.mk (Pu_unit.functor.app (op ⦋0⦌) piK'.t))
      IsMonHom eA_unit.hom := by
    let π₀ := SSet.mapHomotopyCategory
      (simplicialOvercategoryProjection (SSet.const t₀ : (Δ[0] : SSet.{u + 1}) ⟶ X))
    let : π₀.IsEquivalence :=
      (isCategoricalEquivalence_sliceProjection_of_isFinal ht₀).isEquivalence_mapHomotopyCategory
    let : PreservesFiniteProducts π₀ := inferInstance
    let : π₀.Monoidal := Functor.Monoidal.ofChosenFiniteProducts π₀
    have hCompF : SSet.mapHomotopyCategory Pu_unit.functor ⋙ π₀ = slicePullbackFibreFunctor Pu_unit :=
      (congrArg Cat.Hom.toFunctor
        (hoFunctor.map_comp Pu_unit.functor (simplicialOvercategoryProjection (SSet.const t₀)))).symm
    let mIter := @Functor.monObjObj _ _ _ _ _ _ π₀ _
      ((SSet.mapHomotopyCategory Pu_unit.functor).obj (HomotopyCategory.mk piK'.t)) grpPu_unit.toMonObj
    let mComp := @Functor.monObjObj _ _ _ _ _ _ (SSet.mapHomotopyCategory Pu_unit.functor ⋙ π₀)
      (Functor.Monoidal.ofChosenFiniteProducts _).toLaxMonoidal (HomotopyCategory.mk piK'.t) _
    let mFib0 := (slicePullbackFibreFunctor Pu_unit).monObjObj (HomotopyCategory.mk piK'.t)
    let mFib' := (slicePullbackFibreFunctor Pu').monObjObj (HomotopyCategory.mk piK'.t)
    have h1 := isMonHom_id_comp_ofChosenFiniteProducts
      (SSet.mapHomotopyCategory Pu_unit.functor) π₀ (HomotopyCategory.mk piK'.t)
    have h2 : @IsMonHom _ _ _ _ _ mComp mFib0 (𝟙 _) := by
      have hNat := isMonHom_of_natIso_cartesian (eqToIso hCompF) (HomotopyCategory.mk piK'.t)
      have hRefl : (eqToIso hCompF).hom.app (HomotopyCategory.mk piK'.t) = 𝟙 _ := by
        simp only [eqToIso.hom, eqToHom_app]
        exact eqToHom_refl _ rfl
      exact hRefl ▸ hNat
    have h3 := isMonHom_of_natIso_cartesian θ_unit_id (HomotopyCategory.mk piK'.t)
    have h12 := @isMonHom_comp_explicit _ _ _ _ _ _ mIter mComp mFib0 _ _ h1 h2
    have h123 := @isMonHom_comp_explicit _ _ _ _ _ _ mIter mFib0 mFib' _ _ h12 h3
    have h1234 := @isMonHom_comp_explicit _ _ _ _ _ _ mIter mFib' _ _ _ h123 hiso_u'
    have hEq : ((𝟙 _ ≫ 𝟙 _) ≫ θ_unit_id.hom.app (HomotopyCategory.mk piK'.t)) ≫ iso_u'.hom =
        eA_unit.hom := by
      dsimp only [eA_unit]
      simp only [Iso.trans_hom, Iso.app_hom, Category.id_comp]
    exact hEq ▸ h1234
  let u₀_epi : Edge t₀ K0 := uK.ofEq ht₀_eq.symm rfl
  have hu₀_epi : IsEffectiveEpimorphism u₀_epi := by
    have : ∀ {a : X _⦋0⦌} (h : a = tK), IsEffectiveEpimorphism (uK.ofEq h.symm rfl) := by
      intro a h; subst h; exact huK_epi
    exact this ht₀_eq
  let Pu₀ := (nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration u₀_epi).some
  let e_pb_const : HomotopyCategory.mk (Pbang.functor.app (op ⦋0⦌) (Pu_unit.functor.app (op ⦋0⦌) piK'.t)) ≅
      HomotopyCategory.mk (overcategoryVertex πK₁') :=
    pullbackAlongTerminalToConstantSliceIso hX ht₀ hu₀_epi bang Pu₀ Pbang hqK' hlimK' hK₁' hK₂'
      (Pu_unit.functor.app (op ⦋0⦌) piK'.t) eA_unit
  let e₂ : HomotopyCategory.mk (Ps.functor.app (op ⦋0⦌) (P₂.functor.app (op ⦋0⦌) piK'.t)) ≅
      HomotopyCategory.mk (overcategoryVertex πK₁') :=
    (compNatIso α₂ Ps P₂ Pd₂ ≪≫ (compNatIso β₂ Pbang Pu_unit Pd₂).symm).app (HomotopyCategory.mk piK'.t) ≪≫
      e_pb_const
  have he₂_mon :
      letI : MonObj (HomotopyCategory.mk (P₂.functor.app (op ⦋0⦌) piK'.t)) :=
        (SSet.mapHomotopyCategory P₂.functor).monObjObj (HomotopyCategory.mk piK'.t)
      letI mPsP₂ : MonObj (HomotopyCategory.mk (Ps.functor.app (op ⦋0⦌) (P₂.functor.app (op ⦋0⦌) piK'.t))) :=
        (SSet.mapHomotopyCategory Ps.functor).monObjObj (HomotopyCategory.mk (P₂.functor.app (op ⦋0⦌) piK'.t))
      letI := constantSliceGrpObj hqK' hlimK' hK₁' hK₂'
      @IsMonHom _ _ _
        (HomotopyCategory.mk (Ps.functor.app (op ⦋0⦌) (P₂.functor.app (op ⦋0⦌) piK'.t)))
        (HomotopyCategory.mk (overcategoryVertex πK₁')) mPsP₂ _ e₂.hom := by
    let : MonObj (HomotopyCategory.mk (P₂.functor.app (op ⦋0⦌) piK'.t)) :=
      (SSet.mapHomotopyCategory P₂.functor).monObjObj (HomotopyCategory.mk piK'.t)
    let mPsP₂ : MonObj (HomotopyCategory.mk (Ps.functor.app (op ⦋0⦌) (P₂.functor.app (op ⦋0⦌) piK'.t))) :=
      (SSet.mapHomotopyCategory Ps.functor).monObjObj (HomotopyCategory.mk (P₂.functor.app (op ⦋0⦌) piK'.t))
    let mComp1 := @Functor.monObjObj _ _ _ _ _ _
      (SSet.mapHomotopyCategory P₂.functor ⋙ SSet.mapHomotopyCategory Ps.functor)
      (Functor.Monoidal.ofChosenFiniteProducts _).toLaxMonoidal (HomotopyCategory.mk piK'.t) _
    let mComp2 := @Functor.monObjObj _ _ _ _ _ _
      (SSet.mapHomotopyCategory Pu_unit.functor ⋙ SSet.mapHomotopyCategory Pbang.functor)
      (Functor.Monoidal.ofChosenFiniteProducts _).toLaxMonoidal (HomotopyCategory.mk piK'.t) _
    let mPbang : MonObj ((SSet.mapHomotopyCategory Pbang.functor).obj
        ((SSet.mapHomotopyCategory Pu_unit.functor).obj (HomotopyCategory.mk piK'.t))) :=
      @Functor.monObjObj _ _ _ _ _ _ (SSet.mapHomotopyCategory Pbang.functor) _
        ((SSet.mapHomotopyCategory Pu_unit.functor).obj (HomotopyCategory.mk piK'.t)) grpPu_unit.toMonObj
    let := constantSliceGrpObj hqK' hlimK' hK₁' hK₂'
    have h1 := isMonHom_id_comp_ofChosenFiniteProducts
      (SSet.mapHomotopyCategory P₂.functor) (SSet.mapHomotopyCategory Ps.functor) (HomotopyCategory.mk piK'.t)
    have h2 := isMonHom_of_natIso_cartesian
      (compNatIso α₂ Ps P₂ Pd₂ ≪≫ (compNatIso β₂ Pbang Pu_unit Pd₂).symm)
      (HomotopyCategory.mk piK'.t)
    have h3 := @isMonHom_inv_explicit _ _ _ _ _ mPbang mComp2
      (Iso.refl _)
      (isMonHom_id_comp_ofChosenFiniteProducts
        (SSet.mapHomotopyCategory Pu_unit.functor) (SSet.mapHomotopyCategory Pbang.functor)
        (HomotopyCategory.mk piK'.t))
    have h4 := isMonHom_pullbackAlongTerminalToConstantSliceIso (A := A.val) hX ht₀
      ((mem_fullSubcategory_obj_zero _ _).1 A.property) hu₀_epi bang Pu₀
      Pbang hqK' hlimK' hK₁' hK₂' (Pu_unit.functor.app (op ⦋0⦌) piK'.t) eA_unit heA_unit_mon
    have h12 := @isMonHom_comp_explicit _ _ _ _ _ _ mPsP₂ mComp1 mComp2 _ _ h1 h2
    have h123 := @isMonHom_comp_explicit _ _ _ _ _ _ mPsP₂ mComp2 mPbang _ _ h12 h3
    have h1234 := @isMonHom_comp_explicit _ _ _ _ _ _ mPsP₂ mPbang _ _ _ h123 h4
    have hEq :
        ((𝟙 _ ≫ (compNatIso α₂ Ps P₂ Pd₂ ≪≫ (compNatIso β₂ Pbang Pu_unit Pd₂).symm).hom.app
          (HomotopyCategory.mk piK'.t)) ≫ (Iso.refl _).inv) ≫ e_pb_const.hom = e₂.hom := by
      dsimp only [e₂]
      simp only [Iso.trans_hom, Iso.refl_inv, Iso.app_hom, Category.id_comp, Category.comp_id]
    exact hEq ▸ h1234
  -- Step 8: Define `act_K : piK'.t ⊗ (K0 × A) ⟶ piK'.t` and `Φ : K0 × A ⟶ piK'.t` in `h(X_{/K0})`.
  let := constantSliceGrpObj hqK' hlimK' hK₁' hK₂'
  let act_K : HomotopyCategory.mk piK'.t ⊗ HomotopyCategory.mk (overcategoryVertex πK₁') ⟶
      HomotopyCategory.mk piK'.t :=
    (e₁.inv ⊗ₘ e₂.inv) ≫
      Functor.LaxMonoidal.μ (SSet.mapHomotopyCategory Ps.functor)
        (HomotopyCategory.mk (P₁.functor.app (op ⦋0⦌) piK'.t))
        (HomotopyCategory.mk (P₂.functor.app (op ⦋0⦌) piK'.t)) ≫
      (SSet.mapHomotopyCategory Ps.functor).map act₂ ≫ e_m.hom
  let Φ : HomotopyCategory.mk (overcategoryVertex πK₁') ⟶ HomotopyCategory.mk piK'.t :=
    lift (toUnit (HomotopyCategory.mk (overcategoryVertex πK₁')) ≫ η[HomotopyCategory.mk piK'.t])
      (𝟙 (HomotopyCategory.mk (overcategoryVertex πK₁'))) ≫ act_K
  -- Step 9: Compute `(slicePullbackFibreFunctor Pu').map Φ = δ₂ ≫ δ₃` using `θ_s`.
  let e_t_s : Edge tK t₂ := f_s.map ((eilenbergMacLaneObjects X (m + 1)).ι ≫ arrowEndpoint X 0)
  have he_t_s_iso : IsIso (homMk e_t_s) := by
    obtain ⟨h0⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 ht')).isTerminal_homotopyCategory
    obtain ⟨h1⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 ht₂)).isTerminal_homotopyCategory
    exact ⟨⟨h0.from _, h0.hom_ext _ _, h1.hom_ext _ _⟩⟩
  have hsq_s : homMk uK ≫ homMk s₁ = homMk e_t_s ≫ homMk u₂ := arrow_square_em f_s
  let θ_s : SSet.mapHomotopyCategory Ps.functor ⋙ slicePullbackFibreFunctor Pu' ≅
      slicePullbackFibreFunctor Pu₂ :=
    slicePullbackFibreSquareNatIso hX he_t_s_iso hsq_s Pu' Pu₂ Ps
  let δ₁ : (slicePullbackFibreFunctor Pu').obj (HomotopyCategory.mk piK'.t) ≅ I.obj A_comm.X :=
    (slicePullbackFibreFunctor Pu').mapIso e₁.symm ≪≫
      θ_s.app (HomotopyCategory.mk (P₁.functor.app (op ⦋0⦌) piK'.t)) ≪≫ ψ₁
  let δ₂ : (slicePullbackFibreFunctor Pu').obj (HomotopyCategory.mk (overcategoryVertex πK₁')) ≅
      I.obj A_comm.X :=
    (slicePullbackFibreFunctor Pu').mapIso e₂.symm ≪≫
      θ_s.app (HomotopyCategory.mk (P₂.functor.app (op ⦋0⦌) piK'.t)) ≪≫ ψ₂
  let δ₃ : I.obj A_comm.X ≅ (slicePullbackFibreFunctor Pu').obj (HomotopyCategory.mk piK'.t) :=
    ψ_m.symm ≪≫
      (θ_s.app (HomotopyCategory.mk (Pm.functor.app (op ⦋0⦌) piK'.t))).symm ≪≫
      (slicePullbackFibreFunctor Pu').mapIso e_m
  -- Check `IsMonHom` for `δ₁, δ₂, δ₃` via `isMonHom_of_natIso_cartesian θ_s` and `he₁_mon, he₂_mon, hem_mon`.
  have hθs_mon : ∀ {e_i : Edge K₂ K0}
      (P_i : SlicePullback (SSet.const K₂) (SSet.const K0) (SSet.yonedaEquiv.symm e_i.edge))
      [PreservesFiniteProducts (SSet.mapHomotopyCategory P_i.functor)],
      letI : (SSet.mapHomotopyCategory P_i.functor).Monoidal :=
        Functor.Monoidal.ofChosenFiniteProducts _
      letI mP : MonObj (HomotopyCategory.mk (P_i.functor.app (op ⦋0⦌) piK'.t)) :=
        (SSet.mapHomotopyCategory P_i.functor).monObjObj (HomotopyCategory.mk piK'.t)
      letI mPsP : MonObj (HomotopyCategory.mk (Ps.functor.app (op ⦋0⦌) (P_i.functor.app (op ⦋0⦌) piK'.t))) :=
        @Functor.monObjObj _ _ _ _ _ _ (SSet.mapHomotopyCategory Ps.functor) _ _ mP
      letI mLHS : MonObj ((slicePullbackFibreFunctor Pu').obj
          (HomotopyCategory.mk (Ps.functor.app (op ⦋0⦌) (P_i.functor.app (op ⦋0⦌) piK'.t)))) :=
        @Functor.monObjObj _ _ _ _ _ _ (slicePullbackFibreFunctor Pu') _ _ mPsP
      letI mRHS : MonObj ((slicePullbackFibreFunctor Pu₂).obj
          (HomotopyCategory.mk (P_i.functor.app (op ⦋0⦌) piK'.t))) :=
        @Functor.monObjObj _ _ _ _ _ _ (slicePullbackFibreFunctor Pu₂) _ _ mP
      @IsMonHom _ _ _ _ _ mLHS mRHS
        (θ_s.hom.app (HomotopyCategory.mk (P_i.functor.app (op ⦋0⦌) piK'.t))) := by
    intro e_i P_i _
    let : (SSet.mapHomotopyCategory P_i.functor).Monoidal :=
      Functor.Monoidal.ofChosenFiniteProducts _
    let : MonObj (HomotopyCategory.mk (P_i.functor.app (op ⦋0⦌) piK'.t)) :=
      (SSet.mapHomotopyCategory P_i.functor).monObjObj (HomotopyCategory.mk piK'.t)
    let : MonObj (HomotopyCategory.mk (Ps.functor.app (op ⦋0⦌) (P_i.functor.app (op ⦋0⦌) piK'.t))) :=
      (SSet.mapHomotopyCategory Ps.functor).monObjObj
        (HomotopyCategory.mk (P_i.functor.app (op ⦋0⦌) piK'.t))
    let mLHS := (slicePullbackFibreFunctor Pu').monObjObj
      (HomotopyCategory.mk (Ps.functor.app (op ⦋0⦌) (P_i.functor.app (op ⦋0⦌) piK'.t)))
    let mComp := @Functor.monObjObj _ _ _ _ _ _
      (SSet.mapHomotopyCategory Ps.functor ⋙ slicePullbackFibreFunctor Pu')
      (Functor.Monoidal.ofChosenFiniteProducts _).toLaxMonoidal
      (HomotopyCategory.mk (P_i.functor.app (op ⦋0⦌) piK'.t)) _
    let mRHS := (slicePullbackFibreFunctor Pu₂).monObjObj
      (HomotopyCategory.mk (P_i.functor.app (op ⦋0⦌) piK'.t))
    have h1 := isMonHom_id_comp_ofChosenFiniteProducts
      (SSet.mapHomotopyCategory Ps.functor) (slicePullbackFibreFunctor Pu')
      (HomotopyCategory.mk (P_i.functor.app (op ⦋0⦌) piK'.t))
    have h2 := isMonHom_of_natIso_cartesian θ_s
      (HomotopyCategory.mk (P_i.functor.app (op ⦋0⦌) piK'.t))
    have h12 := @isMonHom_comp_explicit _ _ _ _ _ _ mLHS mComp mRHS _ _ h1 h2
    have hEq :
        𝟙 ((slicePullbackFibreFunctor Pu').obj
            ((SSet.mapHomotopyCategory Ps.functor).obj
              (HomotopyCategory.mk (P_i.functor.app (op ⦋0⦌) piK'.t)))) ≫
          θ_s.hom.app (HomotopyCategory.mk (P_i.functor.app (op ⦋0⦌) piK'.t)) =
        θ_s.hom.app (HomotopyCategory.mk (P_i.functor.app (op ⦋0⦌) piK'.t)) :=
      Category.id_comp _
    exact hEq ▸ h12
  have hδ₁_mon :
      letI := (slicePullbackFibreFunctor Pu').monObjObj (HomotopyCategory.mk piK'.t)
      letI := I.monObjObj A_comm.X
      IsMonHom δ₁.hom := by
    let : MonObj (HomotopyCategory.mk (P₁.functor.app (op ⦋0⦌) piK'.t)) :=
      (SSet.mapHomotopyCategory P₁.functor).monObjObj (HomotopyCategory.mk piK'.t)
    let mPsP₁ : MonObj (HomotopyCategory.mk (Ps.functor.app (op ⦋0⦌) (P₁.functor.app (op ⦋0⦌) piK'.t))) :=
      (SSet.mapHomotopyCategory Ps.functor).monObjObj (HomotopyCategory.mk (P₁.functor.app (op ⦋0⦌) piK'.t))
    let mPuK := (slicePullbackFibreFunctor Pu').monObjObj (HomotopyCategory.mk piK'.t)
    let mPuPsP₁ := @Functor.monObjObj _ _ _ _ _ _ (slicePullbackFibreFunctor Pu') _ _ mPsP₁
    let mPu2P₁ := (slicePullbackFibreFunctor Pu₂).monObjObj
      (HomotopyCategory.mk (P₁.functor.app (op ⦋0⦌) piK'.t))
    have h1 := @isMonHom_map_explicit _ _ _ _ _ _ (slicePullbackFibreFunctor Pu') _ _ _ _ mPsP₁
      e₁.inv (@isMonHom_inv_explicit _ _ _ _ _ mPsP₁ _ e₁ he₁_mon)
    have h2 := hθs_mon P₁
    have h3 := hψ₁_mon
    have h12 := @isMonHom_comp_explicit _ _ _ _ _ _ mPuK mPuPsP₁ mPu2P₁ _ _ h1 h2
    have h123 := @isMonHom_comp_explicit _ _ _ _ _ _ mPuK mPu2P₁ (I.monObjObj A_comm.X) _ _ h12 h3
    have hEq : ((slicePullbackFibreFunctor Pu').map e₁.inv ≫
        θ_s.hom.app (HomotopyCategory.mk (P₁.functor.app (op ⦋0⦌) piK'.t))) ≫
        (θ₁.hom.app (HomotopyCategory.mk piK'.t) ≫ c_u.inv) = δ₁.hom := by
      dsimp only [δ₁, ψ₁]
      simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc]
    exact hEq ▸ h123
  have hδ₂_mon :
      letI := (slicePullbackFibreFunctor Pu').monObjObj (HomotopyCategory.mk (overcategoryVertex πK₁'))
      letI := I.monObjObj A_comm.X
      IsMonHom δ₂.hom := by
    let : MonObj (HomotopyCategory.mk (P₂.functor.app (op ⦋0⦌) piK'.t)) :=
      (SSet.mapHomotopyCategory P₂.functor).monObjObj (HomotopyCategory.mk piK'.t)
    let mPsP₂ : MonObj (HomotopyCategory.mk (Ps.functor.app (op ⦋0⦌) (P₂.functor.app (op ⦋0⦌) piK'.t))) :=
      (SSet.mapHomotopyCategory Ps.functor).monObjObj (HomotopyCategory.mk (P₂.functor.app (op ⦋0⦌) piK'.t))
    let mPuConst := (slicePullbackFibreFunctor Pu').monObjObj (HomotopyCategory.mk (overcategoryVertex πK₁'))
    let mPuPsP₂ := @Functor.monObjObj _ _ _ _ _ _ (slicePullbackFibreFunctor Pu') _ _ mPsP₂
    let mPu2P₂ := (slicePullbackFibreFunctor Pu₂).monObjObj
      (HomotopyCategory.mk (P₂.functor.app (op ⦋0⦌) piK'.t))
    have h1 := @isMonHom_map_explicit _ _ _ _ _ _ (slicePullbackFibreFunctor Pu') _ _ _ _ mPsP₂
      e₂.inv (@isMonHom_inv_explicit _ _ _ _ _ mPsP₂ _ e₂ he₂_mon)
    have h2 := hθs_mon P₂
    have h3 := hψ₂_mon
    have h12 := @isMonHom_comp_explicit _ _ _ _ _ _ mPuConst mPuPsP₂ mPu2P₂ _ _ h1 h2
    have h123 := @isMonHom_comp_explicit _ _ _ _ _ _ mPuConst mPu2P₂ (I.monObjObj A_comm.X) _ _ h12 h3
    have hEq : ((slicePullbackFibreFunctor Pu').map e₂.inv ≫
        θ_s.hom.app (HomotopyCategory.mk (P₂.functor.app (op ⦋0⦌) piK'.t))) ≫
        (θ₂.hom.app (HomotopyCategory.mk piK'.t) ≫ c_u.inv) = δ₂.hom := by
      dsimp only [δ₂, ψ₂]
      simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc]
    exact hEq ▸ h123
  have hδ₃_mon :
      letI := I.monObjObj A_comm.X
      letI := (slicePullbackFibreFunctor Pu').monObjObj (HomotopyCategory.mk piK'.t)
      IsMonHom δ₃.hom := by
    let : MonObj (HomotopyCategory.mk (Pm.functor.app (op ⦋0⦌) piK'.t)) :=
      (SSet.mapHomotopyCategory Pm.functor).monObjObj (HomotopyCategory.mk piK'.t)
    let mPsPm : MonObj (HomotopyCategory.mk (Ps.functor.app (op ⦋0⦌) (Pm.functor.app (op ⦋0⦌) piK'.t))) :=
      (SSet.mapHomotopyCategory Ps.functor).monObjObj (HomotopyCategory.mk (Pm.functor.app (op ⦋0⦌) piK'.t))
    let mPuK := (slicePullbackFibreFunctor Pu').monObjObj (HomotopyCategory.mk piK'.t)
    let mPuPsPm := @Functor.monObjObj _ _ _ _ _ _ (slicePullbackFibreFunctor Pu') _ _ mPsPm
    let mPu2Pm := (slicePullbackFibreFunctor Pu₂).monObjObj
      (HomotopyCategory.mk (Pm.functor.app (op ⦋0⦌) piK'.t))
    have h1 := @isMonHom_inv_explicit _ _ _ _ _ mPu2Pm (I.monObjObj A_comm.X) ψ_m hψm_mon
    have h2 := @isMonHom_inv_explicit _ _ _ _ _ mPuPsPm mPu2Pm
      (θ_s.app (HomotopyCategory.mk (Pm.functor.app (op ⦋0⦌) piK'.t))) (hθs_mon Pm)
    have h3 := @isMonHom_map_explicit _ _ _ _ _ _ (slicePullbackFibreFunctor Pu') _ _ _ mPsPm _
      e_m.hom hem_mon
    have h12 := @isMonHom_comp_explicit _ _ _ _ _ _ (I.monObjObj A_comm.X) mPu2Pm mPuPsPm _ _ h1 h2
    have h123 := @isMonHom_comp_explicit _ _ _ _ _ _ (I.monObjObj A_comm.X) mPuPsPm mPuK _ _ h12 h3
    have hEq : (ψ_m.inv ≫ (θ_s.app (HomotopyCategory.mk (Pm.functor.app (op ⦋0⦌) piK'.t))).inv) ≫
        (slicePullbackFibreFunctor Pu').map e_m.hom = δ₃.hom := by
      dsimp only [δ₃]
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
    exact hEq ▸ h123
  -- Prove the fibre action formula `μ_{Pu'} ≫ Pu'.fibre(act_K) = (δ₁ ⊗ₘ δ₂) ≫ μ[I A_comm.X] ≫ δ₃`.
  have hActK_fib :
      Functor.LaxMonoidal.μ (slicePullbackFibreFunctor Pu')
        (HomotopyCategory.mk piK'.t) (HomotopyCategory.mk (overcategoryVertex πK₁')) ≫
        (slicePullbackFibreFunctor Pu').map act_K =
      (δ₁.hom ⊗ₘ δ₂.hom) ≫ @MonObj.mul _ _ _ (I.obj A_comm.X) (I.monObjObj A_comm.X) ≫ δ₃.hom :=
    fibre_map_act_of_parts (SSet.mapHomotopyCategory Ps.functor) (slicePullbackFibreFunctor Pu')
      (slicePullbackFibreFunctor Pu₂) θ_s
      (Y₁ := HomotopyCategory.mk (P₁.functor.app (op ⦋0⦌) piK'.t))
      (Y₂ := HomotopyCategory.mk (P₂.functor.app (op ⦋0⦌) piK'.t))
      (Ym := HomotopyCategory.mk (Pm.functor.app (op ⦋0⦌) piK'.t))
      e₁ e₂ e_m ψ₁ ψ₂ ψ_m act₂
      (@MonObj.mul _ _ _ (I.obj A_comm.X) (I.monObjObj A_comm.X)) hAct₂_fib
  -- Apply `fibre_map_unit_section_eq`: `(slicePullbackFibreFunctor Pu').map Φ = δ₂.hom ≫ δ₃.hom`!
  have hΦ_fib : (slicePullbackFibreFunctor Pu').map Φ = δ₂.hom ≫ δ₃.hom :=
    @fibre_map_unit_section_eq _ _ _ _ _ _ (slicePullbackFibreFunctor Pu') _
      (HomotopyCategory.mk piK'.t) (HomotopyCategory.mk (overcategoryVertex πK₁')) _
      (I.obj A_comm.X) (I.monObjObj A_comm.X) act_K δ₁.hom δ₂.hom δ₃.hom hδ₁_mon hActK_fib
  have hΦ_fib_iso : IsIso ((slicePullbackFibreFunctor Pu').map Φ) := by
    rw [hΦ_fib]; infer_instance
  have : IsIso Φ :=
    isIso_of_slicePullbackFibreFunctor_effectiveEpimorphism hX ht' huK_epi Pu' Φ hΦ_fib_iso
  have hΦ_fib_mon :
      letI := (slicePullbackFibreFunctor Pu').monObjObj (HomotopyCategory.mk (overcategoryVertex πK₁'))
      letI := (slicePullbackFibreFunctor Pu').monObjObj (HomotopyCategory.mk piK'.t)
      IsMonHom ((slicePullbackFibreFunctor Pu').map Φ) := by
    rw [hΦ_fib]
    exact @isMonHom_comp_explicit _ _ _ _ _ _
      ((slicePullbackFibreFunctor Pu').monObjObj (HomotopyCategory.mk (overcategoryVertex πK₁')))
      (I.monObjObj A_comm.X)
      ((slicePullbackFibreFunctor Pu').monObjObj (HomotopyCategory.mk piK'.t))
      δ₂.hom δ₃.hom hδ₂_mon hδ₃_mon
  have hΦ_mon : IsMonHom Φ :=
    isMonHom_of_slicePullback_effectiveEpimorphism hX ht' huK_epi Pu' piK'.isTruncatedObject Φ
      hΦ_fib_mon
  let bandK₀ : GerbeBanding hX m K0 A hqK' hlimK' hK₁' hK₂' :=
    { piData := piK'
      iso := (asIso Φ).symm
      isMonHom := isMonHom_inv_explicit (asIso Φ) hΦ_mon }
  -- Step 10: Twist `bandK₀` so its pullback along `uK` is literally `iso_u'`.
  exact exists_gerbeBanding_twist hX ht' huK_epi hqK' hlimK' hK₁' hK₂' bandK₀ Pu' iso_u' hiso_u'

/-- **Unconditional existence of a canonical banding of `K(A, n)` for all `n = m + 1 ≥ 1`**,
including `n = 1`, derived solely from an abelian group object `A_comm : CommGrp(Disc(X))` and a
basepoint-fibre group isomorphism `iso_u : u^*(π_{m+1} K) ≅ A`. -/
theorem nonempty_gerbeBanding_of_pointIso (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    (m : ℕ) {t K : X _⦋0⦌} (ht : IsFinal X t) (hu : IsGerbe (m + 1) K)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (A_comm : CommGrp (discreteObjectsCategory X))
    (U_A_iso : A_comm.X ≅ HomotopyCategory.mk A)
    {qK : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqK : simplicialJoinInr _ _ ≫ qK = coprod.desc (SSet.const K) (SSet.const A.val))
    (hlimK : IsLimitDiagram qK)
    {πK₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK)) K}
    {πK₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK)) A.val}
    (hK₁ : SSet.yonedaEquiv.symm πK₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qK)
    (hK₂ : SSet.yonedaEquiv.symm πK₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qK)
    (u : Edge t K)
    (piK : SphereHomotopyGroupData hX m K)
    (Pu : SlicePullback (SSet.const t) (SSet.const K) (SSet.yonedaEquiv.symm u.edge))
    (iso_u : (slicePullbackFibreFunctor Pu).obj (HomotopyCategory.mk piK.t) ≅ HomotopyCategory.mk A.val)
    (hiso_u :
      letI := piK.cartSlice
      letI := piK.grpObj
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      letI : PreservesFiniteProducts (slicePullbackFibreFunctor Pu) :=
        preservesFiniteProducts_slicePullbackFibreFunctor hX ht Pu
      letI : (slicePullbackFibreFunctor Pu).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := (slicePullbackFibreFunctor Pu).monObjObj (HomotopyCategory.mk piK.t)
      IsMonHom iso_u.hom) :
    letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
    ∃ bandK : GerbeBanding hX m K A hqK hlimK hK₁ hK₂,
      ∃ hpi : bandK.piData = piK,
        (slicePullbackFibreFunctor Pu).map
          (eqToHom (congrArg (fun d ↦ HomotopyCategory.mk d.t) hpi.symm) ≫ bandK.iso.hom) ≫
          pullbackConstantSliceAtFinalHom Pu πK₁ πK₂ = iso_u.hom := by
  cases m with
  | zero =>
    obtain ⟨ems⟩ := nonempty_emSliceNaturalData_grp hX
    exact nonempty_gerbeBanding_of_commGrp hX ems (CommGrp.forget₂Grp (discreteObjectsCategory X))
      rfl rfl ht hu A A_comm U_A_iso hqK hlimK hK₁ hK₂ u piK Pu iso_u hiso_u
  | succ k =>
    obtain ⟨ems⟩ := nonempty_emSliceNaturalData_commGrp hX k
    exact nonempty_gerbeBanding_of_commGrp hX ems (𝟭 (CommGrp (discreteObjectsCategory X)))
      rfl rfl ht hu A A_comm U_A_iso hqK hlimK hK₁ hK₂ u piK Pu iso_u hiso_u

/-- **Uniqueness of a banding determined by its basepoint fibre.** Any two `GerbeBanding`s of an
`(m + 1)`-gerbe `K` sharing the same `piData` and inducing the same isomorphism `u^*(π_{m+1} K) ≅ A`
at a point `u : 1_X ⟶ K` have identical banding isomorphisms `iso`. -/
theorem gerbeBanding_unique_of_pointIso (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    {m : ℕ} {t K : X _⦋0⦌} (ht : IsFinal X t) (hu : IsGerbe (m + 1) K)
    {A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌}
    [GrpObj (HomotopyCategory.mk A.val)]
    {qK : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqK : simplicialJoinInr _ _ ≫ qK = coprod.desc (SSet.const K) (SSet.const A.val))
    (hlimK : IsLimitDiagram qK)
    {πK₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK)) K}
    {πK₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK)) A.val}
    (hK₁ : SSet.yonedaEquiv.symm πK₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qK)
    (hK₂ : SSet.yonedaEquiv.symm πK₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qK)
    (u : Edge t K)
    (Pu : SlicePullback (SSet.const t) (SSet.const K) (SSet.yonedaEquiv.symm u.edge))
    (b₁ b₂ : GerbeBanding hX m K A hqK hlimK hK₁ hK₂)
    (hpi : b₁.piData = b₂.piData)
    (hPull : (slicePullbackFibreFunctor Pu).map b₁.iso.hom ≫
        pullbackConstantSliceAtFinalHom Pu πK₁ πK₂ =
      (slicePullbackFibreFunctor Pu).map
          (eqToHom (congrArg (fun d ↦ HomotopyCategory.mk d.t) hpi) ≫ b₂.iso.hom) ≫
        pullbackConstantSliceAtFinalHom Pu πK₁ πK₂) :
    b₁.iso.hom = eqToHom (congrArg (fun d ↦ HomotopyCategory.mk d.t) hpi) ≫ b₂.iso.hom := by
  have hu_epi : IsEffectiveEpimorphism u := isEffectiveEpimorphism_point_of_isGerbe hX ht hu u
  have hTrunc : IsTruncatedObject 0 (overcategoryVertex πK₁) :=
    isTruncatedObject_overcategoryVertex_constantSlice hX ht
      ((mem_fullSubcategory_obj_zero _ _).1 A.property) hu_epi hqK hlimK hK₁ hK₂
  apply injective_map_slicePullbackFibreFunctor_of_isTruncatedObject_zero hX ht hu_epi Pu hTrunc
  have : IsIso (pullbackConstantSliceAtFinalHom Pu πK₁ πK₂) :=
    isIso_pullbackConstantSliceAtFinal ht Pu hqK hlimK hK₁ hK₂
  exact (cancel_mono (pullbackConstantSliceAtFinalHom Pu πK₁ πK₂)).1 hPull

/-- **The canonical banding `π_{m+1}(K) ≅ K × A` of `K(A, n)`**, uniquely determined by an abelian
group object `A_comm : CommGrp(Disc(X))` and a basepoint-fibre group isomorphism
`iso_u : u^*(π_{m+1} K) ≅ A` for all `n = m + 1 ≥ 1`. -/
def canonicalGerbeBandingOfPointIso (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    (m : ℕ) {t K : X _⦋0⦌} (ht : IsFinal X t) (hu : IsGerbe (m + 1) K)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (A_comm : CommGrp (discreteObjectsCategory X))
    (U_A_iso : A_comm.X ≅ HomotopyCategory.mk A)
    {qK : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqK : simplicialJoinInr _ _ ≫ qK = coprod.desc (SSet.const K) (SSet.const A.val))
    (hlimK : IsLimitDiagram qK)
    {πK₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK)) K}
    {πK₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK)) A.val}
    (hK₁ : SSet.yonedaEquiv.symm πK₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qK)
    (hK₂ : SSet.yonedaEquiv.symm πK₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qK)
    (u : Edge t K)
    (piK : SphereHomotopyGroupData hX m K)
    (Pu : SlicePullback (SSet.const t) (SSet.const K) (SSet.yonedaEquiv.symm u.edge))
    (iso_u : (slicePullbackFibreFunctor Pu).obj (HomotopyCategory.mk piK.t) ≅ HomotopyCategory.mk A.val)
    (hiso_u :
      letI := piK.cartSlice
      letI := piK.grpObj
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      letI : PreservesFiniteProducts (slicePullbackFibreFunctor Pu) :=
        preservesFiniteProducts_slicePullbackFibreFunctor hX ht Pu
      letI : (slicePullbackFibreFunctor Pu).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := (slicePullbackFibreFunctor Pu).monObjObj (HomotopyCategory.mk piK.t)
      IsMonHom iso_u.hom) :
    letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
    GerbeBanding hX m K A hqK hlimK hK₁ hK₂ :=
  (nonempty_gerbeBanding_of_pointIso hX m ht hu A A_comm U_A_iso hqK hlimK hK₁ hK₂ u piK Pu iso_u
    hiso_u).choose

theorem canonicalGerbeBandingOfPointIso_piData (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    (m : ℕ) {t K : X _⦋0⦌} (ht : IsFinal X t) (hu : IsGerbe (m + 1) K)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (A_comm : CommGrp (discreteObjectsCategory X))
    (U_A_iso : A_comm.X ≅ HomotopyCategory.mk A)
    {qK : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqK : simplicialJoinInr _ _ ≫ qK = coprod.desc (SSet.const K) (SSet.const A.val))
    (hlimK : IsLimitDiagram qK)
    {πK₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK)) K}
    {πK₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK)) A.val}
    (hK₁ : SSet.yonedaEquiv.symm πK₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qK)
    (hK₂ : SSet.yonedaEquiv.symm πK₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qK)
    (u : Edge t K)
    (piK : SphereHomotopyGroupData hX m K)
    (Pu : SlicePullback (SSet.const t) (SSet.const K) (SSet.yonedaEquiv.symm u.edge))
    (iso_u : (slicePullbackFibreFunctor Pu).obj (HomotopyCategory.mk piK.t) ≅ HomotopyCategory.mk A.val)
    (hiso_u :
      letI := piK.cartSlice
      letI := piK.grpObj
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      letI : PreservesFiniteProducts (slicePullbackFibreFunctor Pu) :=
        preservesFiniteProducts_slicePullbackFibreFunctor hX ht Pu
      letI : (slicePullbackFibreFunctor Pu).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := (slicePullbackFibreFunctor Pu).monObjObj (HomotopyCategory.mk piK.t)
      IsMonHom iso_u.hom) :
    letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
    (canonicalGerbeBandingOfPointIso hX m ht hu A A_comm U_A_iso hqK hlimK hK₁ hK₂ u piK Pu iso_u
      hiso_u).piData = piK :=
  (nonempty_gerbeBanding_of_pointIso hX m ht hu A A_comm U_A_iso hqK hlimK hK₁ hK₂ u piK Pu iso_u
    hiso_u).choose_spec.choose

theorem canonicalGerbeBandingOfPointIso_pullback (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    (m : ℕ) {t K : X _⦋0⦌} (ht : IsFinal X t) (hu : IsGerbe (m + 1) K)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (A_comm : CommGrp (discreteObjectsCategory X))
    (U_A_iso : A_comm.X ≅ HomotopyCategory.mk A)
    {qK : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqK : simplicialJoinInr _ _ ≫ qK = coprod.desc (SSet.const K) (SSet.const A.val))
    (hlimK : IsLimitDiagram qK)
    {πK₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK)) K}
    {πK₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK)) A.val}
    (hK₁ : SSet.yonedaEquiv.symm πK₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qK)
    (hK₂ : SSet.yonedaEquiv.symm πK₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qK)
    (u : Edge t K)
    (piK : SphereHomotopyGroupData hX m K)
    (Pu : SlicePullback (SSet.const t) (SSet.const K) (SSet.yonedaEquiv.symm u.edge))
    (iso_u : (slicePullbackFibreFunctor Pu).obj (HomotopyCategory.mk piK.t) ≅ HomotopyCategory.mk A.val)
    (hiso_u :
      letI := piK.cartSlice
      letI := piK.grpObj
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      letI : PreservesFiniteProducts (slicePullbackFibreFunctor Pu) :=
        preservesFiniteProducts_slicePullbackFibreFunctor hX ht Pu
      letI : (slicePullbackFibreFunctor Pu).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := (slicePullbackFibreFunctor Pu).monObjObj (HomotopyCategory.mk piK.t)
      IsMonHom iso_u.hom) :
    letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
    (slicePullbackFibreFunctor Pu).map
        (eqToHom (congrArg (fun d ↦ HomotopyCategory.mk d.t)
          (canonicalGerbeBandingOfPointIso_piData hX m ht hu A A_comm U_A_iso hqK hlimK hK₁ hK₂ u
            piK Pu iso_u hiso_u).symm) ≫
          (canonicalGerbeBandingOfPointIso hX m ht hu A A_comm U_A_iso hqK hlimK hK₁ hK₂ u piK Pu
            iso_u hiso_u).iso.hom) ≫
        pullbackConstantSliceAtFinalHom Pu πK₁ πK₂ = iso_u.hom :=
  (nonempty_gerbeBanding_of_pointIso hX m ht hu A A_comm U_A_iso hqK hlimK hK₁ hK₂ u piK Pu iso_u
    hiso_u).choose_spec.choose_spec

end CanonicalGerbeBanding

/-! ## Section 3: Exact printed HTT Lemma 7.2.2.24 -/

section Lemma72224

omit [X.Quasicategory] in
/-- Convert an arrow `u : ArrowShape ⟶ X` into an `Edge` from its source to its target. -/
def edgeOfArrowShape (u : ArrowShape.{u + 1} ⟶ X) :
    Edge (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ u))
      (SSet.yonedaEquiv (UndercategoryMappingFiber.targetPoint ≫ u)) :=
  Edge.mk (SSet.yonedaEquiv (arrowShapeIso.inv ≫ u))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have h : stdSimplex.δ (1 : Fin 2) ≫ arrowShapeIso.{u + 1}.inv =
          UndercategoryMappingFiber.sourcePoint := by
        rw [← sourcePoint_arrowShapeIso, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [h])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have h : stdSimplex.δ (0 : Fin 2) ≫ arrowShapeIso.{u + 1}.inv =
          UndercategoryMappingFiber.targetPoint := by
        rw [← targetPoint_arrowShapeIso, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [h])

omit [X.Quasicategory] in
/-- The underlying `1`-simplex of `edgeOfArrowShape u`. -/
theorem edgeOfArrowShape_edge (u : ArrowShape.{u + 1} ⟶ X) :
    (edgeOfArrowShape u).edge = SSet.yonedaEquiv (arrowShapeIso.inv ≫ u) := by
  rfl

/-- The map `(discreteObjectsInclusion X).map e.hom` is a monoid homomorphism from
`(discreteObjectsInclusion X).obj G.X` to `HomotopyCategory.mk A.val` equipped with
`grpObjOfDiscreteIso hX A G e`. -/
theorem isMonHom_grpObjOfDiscreteIso (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (G : Grp (discreteObjectsCategory X)) (e : G.X ≅ HomotopyCategory.mk A) :
    letI : PreservesFiniteProducts (discreteObjectsInclusion X) :=
      preservesFiniteProducts_discreteObjectsInclusion
        hX.connectivityAmbient.admitsFiniteColimits_op
    letI : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
    @IsMonHom _ _ _ ((discreteObjectsInclusion X).obj G.X) (HomotopyCategory.mk A.val)
      ((discreteObjectsInclusion X).monObjObj G.X)
      (grpObjOfDiscreteIso hX A G e).toMonObj
      ((discreteObjectsInclusion X).map e.hom) := by
  let : PreservesFiniteProducts (discreteObjectsInclusion X) :=
    preservesFiniteProducts_discreteObjectsInclusion
      hX.connectivityAmbient.admitsFiniteColimits_op
  let : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let : GrpObj ((discreteObjectsInclusion X).obj G.X) := (discreteObjectsInclusion X).grpObjObj
  exact isMonHom_grpObjOfIso ((discreteObjectsInclusion X).mapIso e)

/-- **HTT Lemma 7.2.2.24 (April 9, 2017 printed pp. 732–733, trivial Kan fibration).**
Let `X` be an `∞`-topos, `n = m + 1 ≥ 1` (including `n = 1`), and `A` an abelian group object in
`Disc(X)`. Let `x` be an `n`-gerbe equipped with a fixed banding `bandx : π_n(x) ≅ x × A`, and let
`u : 1_X ⟶ K` be an `n`-Eilenberg–MacLane object classified by `A` via a basepoint-fibre group
isomorphism `iso_u : u^*(π_n K) ≅ A`. Equipping `K` with its unique canonical banding
`canonicalGerbeBandingOfPointIso`, precomposition with `u` on the identity-band summand
`Map_X^φ(K, x) ⟶ Map_X(1_X, x)` is a trivial Kan fibration (`(monomorphisms SSet).rlp`). -/
theorem rlp_monomorphisms_bandedGerbePrecomposition_lemma_7_2_2_24
    (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    (m : ℕ)
    (u : ArrowShape.{u + 1} ⟶ X) (x : X _⦋0⦌)
    (ht : IsFinal X (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ u)))
    (hu : IsGerbe (m + 1) (SSet.yonedaEquiv (UndercategoryMappingFiber.targetPoint ≫ u)))
    (hx : IsGerbe (m + 1) x)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (A_comm : CommGrp (discreteObjectsCategory X))
    (U_A_iso : A_comm.X ≅ HomotopyCategory.mk A)
    {qK : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqK : simplicialJoinInr _ _ ≫ qK =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ u))) (SSet.const A.val))
    (hlimK : IsLimitDiagram qK)
    {πK₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK))
      (SSet.yonedaEquiv (targetPoint ≫ u))}
    {πK₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK)) A.val}
    (hK₁ : SSet.yonedaEquiv.symm πK₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qK)
    (hK₂ : SSet.yonedaEquiv.symm πK₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qK)
    {qx : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqx : simplicialJoinInr _ _ ≫ qx = coprod.desc (SSet.const x) (SSet.const A.val))
    (hlimx : IsLimitDiagram qx)
    {πx₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx)) x}
    {πx₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx)) A.val}
    (hx₁ : SSet.yonedaEquiv.symm πx₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qx)
    (hx₂ : SSet.yonedaEquiv.symm πx₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qx)
    (piK : SphereHomotopyGroupData hX m (SSet.yonedaEquiv (targetPoint ≫ u)))
    (Pu : SlicePullback (SSet.const (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ u)))
      (SSet.const (SSet.yonedaEquiv (UndercategoryMappingFiber.targetPoint ≫ u)))
      (SSet.yonedaEquiv.symm (edgeOfArrowShape u).edge))
    (iso_u : (slicePullbackFibreFunctor Pu).obj (HomotopyCategory.mk piK.t) ≅ HomotopyCategory.mk A.val)
    (hiso_u :
      letI := piK.cartSlice
      letI := piK.grpObj
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      letI : PreservesFiniteProducts (slicePullbackFibreFunctor Pu) :=
        preservesFiniteProducts_slicePullbackFibreFunctor hX ht Pu
      letI : (slicePullbackFibreFunctor Pu).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := (slicePullbackFibreFunctor Pu).monObjObj (HomotopyCategory.mk piK.t)
      IsMonHom iso_u.hom)
    (bandx :
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      GerbeBanding hX m x A hqx hlimx hx₁ hx₂) :
    letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
    let bandK := canonicalGerbeBandingOfPointIso hX m ht hu A A_comm U_A_iso hqK hlimK hK₁ hK₂
      (edgeOfArrowShape u) piK Pu iso_u hiso_u
    (monomorphisms SSet.{u + 1}).rlp
      (summandPrecompositionMap u (SSet.const x)
        (compositionSummandOfHomPred u x
          (fun f ↦
            inducedSliceEndOfBanding hX A hqK hlimK hK₁ hK₂ hqx hlimx hx₁ hx₂ bandK bandx f =
              𝟙 _))) := by
  let := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
  let bandK := canonicalGerbeBandingOfPointIso hX m ht hu A A_comm U_A_iso hqK hlimK hK₁ hK₂
    (edgeOfArrowShape u) piK Pu iso_u hiso_u
  cases m with
  | zero =>
    exact rlp_monomorphisms_bandedGerbePrecomposition_grp hX u x ht hu hx A hqK hlimK hK₁ hK₂
      hqx hlimx hx₁ hx₂ A_comm.toGrp U_A_iso bandK bandx
  | succ k =>
    exact rlp_monomorphisms_bandedGerbePrecomposition_commGrp hX k u x ht hu hx A hqK hlimK hK₁ hK₂
      hqx hlimx hx₁ hx₂ A_comm U_A_iso bandK bandx

/-- **HTT Lemma 7.2.2.24 (April 9, 2017 printed pp. 732–733, simplicial homotopy equivalence).**
Under the exact hypotheses of HTT Lemma 7.2.2.24 (uniform for all `n = m + 1 ≥ 1`, including
`n = 1`, with fixed banding `bandx` of `x` and canonical derived banding of `K(A, n)`),
precomposition with `u` induces a simplicial homotopy equivalence
`θ_φ : Map_X^φ(K(A, n), x) ⟶ Map_X(1_X, x)`. -/
theorem hasSimplicialHomotopyInverse_bandedGerbePrecomposition_lemma_7_2_2_24
    (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    (m : ℕ)
    (u : ArrowShape.{u + 1} ⟶ X) (x : X _⦋0⦌)
    (ht : IsFinal X (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ u)))
    (hu : IsGerbe (m + 1) (SSet.yonedaEquiv (UndercategoryMappingFiber.targetPoint ≫ u)))
    (hx : IsGerbe (m + 1) x)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (A_comm : CommGrp (discreteObjectsCategory X))
    (U_A_iso : A_comm.X ≅ HomotopyCategory.mk A)
    {qK : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqK : simplicialJoinInr _ _ ≫ qK =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ u))) (SSet.const A.val))
    (hlimK : IsLimitDiagram qK)
    {πK₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK))
      (SSet.yonedaEquiv (targetPoint ≫ u))}
    {πK₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK)) A.val}
    (hK₁ : SSet.yonedaEquiv.symm πK₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qK)
    (hK₂ : SSet.yonedaEquiv.symm πK₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qK)
    {qx : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqx : simplicialJoinInr _ _ ≫ qx = coprod.desc (SSet.const x) (SSet.const A.val))
    (hlimx : IsLimitDiagram qx)
    {πx₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx)) x}
    {πx₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx)) A.val}
    (hx₁ : SSet.yonedaEquiv.symm πx₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qx)
    (hx₂ : SSet.yonedaEquiv.symm πx₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qx)
    (piK : SphereHomotopyGroupData hX m (SSet.yonedaEquiv (targetPoint ≫ u)))
    (Pu : SlicePullback (SSet.const (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ u)))
      (SSet.const (SSet.yonedaEquiv (UndercategoryMappingFiber.targetPoint ≫ u)))
      (SSet.yonedaEquiv.symm (edgeOfArrowShape u).edge))
    (iso_u : (slicePullbackFibreFunctor Pu).obj (HomotopyCategory.mk piK.t) ≅ HomotopyCategory.mk A.val)
    (hiso_u :
      letI := piK.cartSlice
      letI := piK.grpObj
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      letI : PreservesFiniteProducts (slicePullbackFibreFunctor Pu) :=
        preservesFiniteProducts_slicePullbackFibreFunctor hX ht Pu
      letI : (slicePullbackFibreFunctor Pu).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := (slicePullbackFibreFunctor Pu).monObjObj (HomotopyCategory.mk piK.t)
      IsMonHom iso_u.hom)
    (bandx :
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      GerbeBanding hX m x A hqx hlimx hx₁ hx₂) :
    letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
    let bandK := canonicalGerbeBandingOfPointIso hX m ht hu A A_comm U_A_iso hqK hlimK hK₁ hK₂
      (edgeOfArrowShape u) piK Pu iso_u hiso_u
    HasSimplicialHomotopyInverse
      (summandPrecompositionMap u (SSet.const x)
        (compositionSummandOfHomPred u x
          (fun f ↦
            inducedSliceEndOfBanding hX A hqK hlimK hK₁ hK₂ hqx hlimx hx₁ hx₂ bandK bandx f =
              𝟙 _))) := by
  let := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
  let bandK := canonicalGerbeBandingOfPointIso hX m ht hu A A_comm U_A_iso hqK hlimK hK₁ hK₂
    (edgeOfArrowShape u) piK Pu iso_u hiso_u
  cases m with
  | zero =>
    exact hasSimplicialHomotopyInverse_bandedGerbePrecomposition_grp_unconditional hX u x ht hu hx
      A hqK hlimK hK₁ hK₂ hqx hlimx hx₁ hx₂ A_comm.toGrp U_A_iso bandK bandx
  | succ k =>
    exact hasSimplicialHomotopyInverse_bandedGerbePrecomposition_commGrp_unconditional hX k u x ht
      hu hx A hqK hlimK hK₁ hK₂ hqx hlimx hx₁ hx₂ A_comm U_A_iso bandK bandx

end Lemma72224

end

end HigherToposTheory.BandedGerbeLemma
