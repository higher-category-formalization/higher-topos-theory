module

public import HigherToposTheory.Chapter5.LocalObjectsAndEquivalences
public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
public import HigherToposTheory.Chapter6.TopologicalLocalizations.PresheafCompactness
public import HigherToposTheory.Chapter6.TopologicalLocalizations.TopologicalClassCorrespondence
public import HigherToposTheory.Chapter6.TopologicalLocalizations.TransfiniteDiagrams

import all HigherToposTheory.Chapter1.SimplicialJoin
import HigherToposTheory.Chapter1.MappingSpaces
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import all HigherToposTheory.Chapter5.CartesianCorrespondenceMapping
import all HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter5.LocallySmallFunctorQuasicategories
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter5.SmallSetLocalizations
import all HigherToposTheory.Chapter5.Localizations
import all HigherToposTheory.Chapter5.LocalizationLeftAdjoints
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import all HigherToposTheory.Chapter5.StronglySaturatedSpaceTensor
import HigherToposTheory.Chapter5.StronglySaturatedUndercategories
import all HigherToposTheory.Chapter6.ArrowPullbacks
import HigherToposTheory.Chapter6.ConnectivityBaseChange
import all HigherToposTheory.Chapter6.InfinityConnectiveLifting
import all HigherToposTheory.Chapter6.LimitsInSlices
import HigherToposTheory.Chapter6.RelativelyCompactFilteredApex
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.CoherentSquareShapes
import LeanFormalizations.Quasicategories.OvercategoryOpposite
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso

/-!
# Localization of presheaf ∞-categories at a small set of morphisms

Formalization of
[HTT Proposition 5.5.4.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=500)
(April 9, 2017, PDF p. 500, printed p. 482) for `presheaves A` (`A : SSet.{u}`):

For any `u`-small set `S : Set ((Δ[1] : SSet.{u + 1}) ⟶ presheaves A)` (clause numbers follow the
source):

- (1) `exists_local_in_stronglySaturatedClosure_presheaves`: every presheaf `x ∈ presheaves A`
  admits a morphism `f : x ⟶ y` in `stronglySaturatedClosure.{u + 1, u} S` with `y` `S`-local.
- (3) `isReflectiveSubcategory_localObjects_presheaves`: the full subcategory of `S`-local
  presheaves is a reflective subcategory of `presheaves A`.
- (4), (i) ⇔ (ii) `isLocalEquivalence_iff_mem_stronglySaturatedClosure_presheaves`: the `S`-local
  equivalences coincide with `stronglySaturatedClosure.{u + 1, u} S`.
- (4), (ii) ⇔ (iii) `invertedArrows_eq_stronglySaturatedClosure_presheaves`: any localization functor
  `L : presheaves A ⟶ fullSubcategory (presheaves A) (localObjectProperty S)` inverts precisely
  `stronglySaturatedClosure.{u + 1, u} S`.

Clauses (1), (3) and (4), (i) ⇔ (ii) are specializations of the general presentable
forms in `Chapter5/SmallSetLocalizations`
(`IsPresentableQuasicategory.exists_edge_mem_stronglySaturatedClosure_isLocal`,
`IsPresentableQuasicategory.isReflectiveSubcategory_isLocal` and
`IsPresentableQuasicategory.isLocalEquivalence_iff_mem_stronglySaturatedClosure`) along
`isPresentableQuasicategory_printedPresheaves`. Clause (2), presentability of the local
subcategory, is not proved here. `localObjectProperty` and the characterization of localization
morphisms are the shared ones from `Chapter5/LocalObjectsAndEquivalences` (HTT Definition 5.5.4.1).
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed MorphismProperty
  Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories hiding IsPullbackSquare rightMappingSpace
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 0: Small public and private helpers -/

/-- The `Edge` associated to a 1-simplex `f : Δ[1] ⟶ X` with explicit source `edgeSource f` and
target `edgeTarget f`. -/
@[expose] def simplicialEdge {X : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ X) :
    Edge (edgeSource f) (edgeTarget f) :=
  Edge.mk (SSet.yonedaEquiv f)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const])

private theorem edgeSource_eq_yonedaEquiv_δ₁ {X : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ X) :
    edgeSource f = SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f) := by
  rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]

private theorem edgeTarget_eq_yonedaEquiv_δ₀ {X : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ X) :
    edgeTarget f = SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f) := by
  rw [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]

private theorem isIso_homMk_iff_of_edge_eq {X : SSet.{u}} {a b a' b' : X _⦋0⦌}
    {e : Edge a b} {e' : Edge a' b'} (he : e.edge = e'.edge) :
    IsIso (homMk e) ↔ IsIso (homMk e') := by
  obtain rfl : a = a' := by rw [← e.src_eq, he, e'.src_eq]
  obtain rfl : b = b' := by rw [← e.tgt_eq, he, e'.tgt_eq]
  obtain rfl : e = e' := Edge.ext he
  rfl

private theorem const_app_zero {X : SSet.{u}} (x : X _⦋0⦌) (t : (Δ[0] : SSet.{u}) _⦋0⦌) :
    (SSet.const x).app (op ⦋0⦌) t = x := by
  rw [SSet.const_app]
  have h0 : (⦋0⦌ : SimplexCategory).const ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
  change (X.map ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0).op) x = x
  rw [h0]; simp

private theorem δ_comp_opIso_inv {n : ℕ} (i : Fin (n + 2)) :
    stdSimplex.δ.{u} i ≫ (stdSimplex.opIso ⦋n + 1⦌).inv =
      (stdSimplex.opIso ⦋n⦌).inv ≫ opFunctor.map (stdSimplex.δ i.rev) := by
  have h := LeanFormalizations.Quasicategories.stdSimplex_opIso_inv_naturality.{u}
    (SimplexCategory.δ i)
  have hrev : SimplexCategory.rev.map (SimplexCategory.δ i) = SimplexCategory.δ i.rev := by
    apply SimplexCategory.Hom.ext
    ext j
    change ((i.succAbove j.rev).rev : ℕ) = (i.rev.succAbove j : ℕ)
    rw [Fin.rev_succAbove, Fin.rev_rev]
  rw [hrev] at h
  exact h

private theorem δ₁_comp_joinStdIso_0_0_inv :
    stdSimplex.δ.{u} (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
  rw [Iso.comp_inv_eq]
  exact (LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl.{u}).symm

private theorem δ₀_comp_joinStdIso_0_0_inv :
    stdSimplex.δ.{u} (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
  rw [Iso.comp_inv_eq]
  exact (LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr.{u}).symm

private theorem δ₂_comp_joinStdIso_1_0_inv :
    stdSimplex.δ.{u} (2 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
      simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0] := by
  rw [Iso.comp_inv_eq]
  have h := LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl.{u} 1 0
  have hmap : AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ = SimplexCategory.δ (2 : Fin 3) := by
    ext j; fin_cases j <;> rfl
  rw [hmap] at h
  exact h.symm

private theorem δ_castSucc_comp_joinStdIso_1_0_inv (i : Fin 2) :
    stdSimplex.δ.{u} i.castSucc ≫ (simplicialJoinStdIso 1 0).inv =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
  rw [Iso.comp_inv_eq, Category.assoc]
  symm
  rw [Iso.inv_comp_eq]
  have hnat := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u}
    (SimplexCategory.δ i) (𝟙 ⦋0⦌)
  have hδ : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋0⦌) =
      SimplexCategory.δ i.castSucc := by
    ext j; fin_cases i <;> fin_cases j <;> rfl
  rw [hδ, CategoryTheory.Functor.map_id] at hnat
  exact hnat

/-! ### Section 1: Precomposition equivalence bridge and local object property -/

/-- Precomposition with an edge `f : Δ[1] ⟶ X` on the enriched geometric Hom objects into `z` is
invertible in `H` if and only if the represented edge `representedEdge z f` in `spaces` is an
equivalence. -/
theorem isIso_eHomWhiskerRight_iff_isEquivalenceEdge_representedEdge
    {X : SSet.{u}} [X.Quasicategory] (f : (Δ[1] : SSet.{u}) ⟶ X) (z : X _⦋0⦌) :
    IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory
      (ForgetEnrichment.homOf SimplicialGeometricHomotopyCategory
        (SimplicialMap.homotopyEnrichmentEdge f))
      (ForgetEnrichment.of SimplicialGeometricHomotopyCategory
        (SimplicialMap.homotopyEnrichmentVertex X z))) ↔
    IsEquivalenceEdge (LocalEquivalences.representedEdge z f) := by
  let p := simplicialOvercategoryProjection (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)
  let q := leftJoinExtensionsProjection (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)
  have hp : rightFibrations p :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)
  have hq : rightFibrations q := rightFibrations_leftJoinExtensionsProjection _
  have hw : (simplicialOvercategoryIsoShared (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).inv ≫ p = q := by
    have h : (simplicialOvercategoryIsoShared (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).hom ≫ q = p :=
      simplicialOvercategoryIsoShared_projection (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)
    rw [← h, Iso.inv_hom_id_assoc]
  rw [← map_edgePrecomp_eq_eHomWhiskerRight,
    isIso_map_edgePrecomp_iff_representableSectionRestriction,
    LocalEquivalences.geometric_restrict_iff_of_right hp f (stdSimplex.δ (1 : Fin 2))]
  have hIsoSec :
      simplicialGeometricWeakEquivalences (sectionSpaceRestriction (stdSimplex.δ (1 : Fin 2)) p f) ↔
      simplicialGeometricWeakEquivalences (sectionSpaceRestriction (stdSimplex.δ (1 : Fin 2)) q f) :=
    (geometric_sectionSpaceRestriction_iff_of_targetIso
      (simplicialOvercategoryIsoShared (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).symm hw f
      (stdSimplex.δ (1 : Fin 2))).symm
  rw [hIsoSec, ← LocalEquivalences.isIso_reverseEdgeTransport_iff_geometricRestriction q hq f]
  exact LocalEquivalences.isIso_nativePrecomposition_iff_representedEdge z f

/-- Any left adjoint `L` to the inclusion of `localObjectProperty S` inverts precisely the
`S`-local equivalences. -/
theorem mem_invertedArrows_localObjectProperty_iff {X : SSet.{u}} [X.Quasicategory]
    (S : Set ((Δ[1] : SSet.{u}) ⟶ X))
    {L : X ⟶ (fullSubcategory X (localObjectProperty S) : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory X (localObjectProperty S)).ι)
    (f : (Δ[1] : SSet.{u}) ⟶ X) :
    f ∈ invertedArrows L ↔ LocalEquivalences.IsLocalEquivalence S f := by
  let P := localObjectProperty S
  let : (fullSubcategory X P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation L
    (fullSubcategory X P).ι).1 hL
  let e := edgeOfSimplicialMap f
  have h1 : SimplicialMap.homotopyEnrichmentEdge f = homotopyEnrichmentEdge e :=
    (homotopyEnrichmentEdge_raw f).symm
  have h2 : SimplicialMap.homotopyEnrichmentEdge (f ≫ L) = homotopyEnrichmentEdge (e.map L) := by
    have hm : (e.map L).edge = (edgeOfSimplicialMap (f ≫ L)).edge :=
      (SSet.yonedaEquiv_comp f L).symm
    have heq : e.map L = edgeOfSimplicialMap (f ≫ L) := Edge.ext hm
    rw [heq, homotopyEnrichmentEdge_raw]
  have hIsoAt (z : (fullSubcategory X P : SSet.{u}) _⦋0⦌) :
      IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory
        (ForgetEnrichment.homOf SimplicialGeometricHomotopyCategory
          (SimplicialMap.homotopyEnrichmentEdge (f ≫ L)))
        (ForgetEnrichment.of SimplicialGeometricHomotopyCategory
          (SimplicialMap.homotopyEnrichmentVertex _ z))) ↔
      IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory
        (ForgetEnrichment.homOf SimplicialGeometricHomotopyCategory
          (SimplicialMap.homotopyEnrichmentEdge f))
        (ForgetEnrichment.of SimplicialGeometricHomotopyCategory
          (SimplicialMap.homotopyEnrichmentVertex X z.val))) := by
    rw [h1, h2]
    let := η.isIso_geometricHomMap hη (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) z
    let := η.isIso_geometricHomMap hη (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) z
    have hnat := LocalizationLeftAdjoints.unitHom_precomp η e z
    change IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory (eEdge (e.map L))
        (eVertex _ z)) ↔
      IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory (eEdge e) (eVertex X z.val))
    rw [← isIso_comp_right_iff _ (η.geometricHomMap (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) z),
      hnat]
    exact isIso_comp_left_iff _ _
  have hInv_iff : f ∈ invertedArrows L ↔ IsIso (homMk (edgeOfSimplicialMap (f ≫ L))) := by
    change Nonempty (Edge.mk' (SSet.yonedaEquiv (f ≫ L))).InvStruct ↔ _
    rw [← isIso_homMk_iff_nonempty_invStruct]
    have hm : (Edge.mk' (SSet.yonedaEquiv (f ≫ L))).edge = (edgeOfSimplicialMap (f ≫ L)).edge := rfl
    exact isIso_homMk_iff_of_edge_eq hm
  rw [hInv_iff]
  constructor
  · intro hf z hz
    have hzP : z ∈ (fullSubcategory X P).obj (op ⦋0⦌) :=
      (mem_fullSubcategory_obj_zero P z).2 ((localObjectProperty_mk S z).2 hz)
    let z' : (fullSubcategory X P : SSet.{u}) _⦋0⦌ := ⟨z, hzP⟩
    rw [← isIso_eHomWhiskerRight_iff_isEquivalenceEdge_representedEdge]
    refine (hIsoAt z').1 ?_
    have : IsIso (ForgetEnrichment.homOf SimplicialGeometricHomotopyCategory
        (SimplicialMap.homotopyEnrichmentEdge (f ≫ L))) := by
      rw [← homotopyEnrichmentEdge_raw (f ≫ L)]
      exact (isIso_eEdge_iff (edgeOfSimplicialMap (f ≫ L))).2 hf
    exact isIso_preHom _ _
  · intro hf
    let eL := edgeOfSimplicialMap (f ≫ L)
    have hpre (z : (fullSubcategory X P : SSet.{u}) _⦋0⦌) :
        IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory (eEdge eL) (eVertex _ z)) := by
      change IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory
        (ForgetEnrichment.homOf SimplicialGeometricHomotopyCategory (homotopyEnrichmentEdge eL))
        (ForgetEnrichment.of SimplicialGeometricHomotopyCategory
          (SimplicialMap.homotopyEnrichmentVertex _ z)))
      rw [homotopyEnrichmentEdge_raw (f ≫ L)]
      refine (hIsoAt z).2 ((isIso_eHomWhiskerRight_iff_isEquivalenceEdge_representedEdge f z.val).2 ?_)
      exact hf z.val ((localObjectProperty_mk S z.val).1 ((mem_fullSubcategory_obj_zero P z.val).1 z.property))
    have := hpre ((f ≫ L).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
    have := hpre ((f ≫ L).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
    exact (isIso_eEdge_iff eL).1 (isIso_of_preHom (eEdge eL))

/-! ### Section 2: Sphere-cotensor lifting arrows and locality criterion -/

private theorem small_stdSimplex_ulift (n : SimplexCategory) :
    FunctorToTypes.Small.{u} (SSet.stdSimplex.{u + 1}.obj n) := by
  intro d
  let : Finite ((SSet.stdSimplex.{u + 1}.obj n).obj d) :=
    Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
  infer_instance

private theorem small_boundary (n : ℕ) :
    FunctorToTypes.Small.{u} (∂Δ[n] : SSet.{u + 1}) := by
  intro d
  let : Small.{u} ((Δ[n] : SSet.{u + 1}).obj d) := small_stdSimplex_ulift ⦋n⦌ d
  exact small_of_injective ((mono_iff_injective ((SSet.boundary n).ι.app d)).1 inferInstance)

private theorem small_boundary_rightCone (n : ℕ) :
    FunctorToTypes.Small.{u} (simplicialJoin (∂Δ[n + 1] : SSet.{u + 1}) Δ[0]) := by
  intro d
  let m : simplicialJoin (∂Δ[n + 1] : SSet.{u + 1}) Δ[0] ⟶ (Δ[n + 1 + 0 + 1] : SSet.{u + 1}) :=
    simplicialJoinBifunctor.map ((SSet.boundary (n + 1)).ι ×ₘ 𝟙 Δ[0]) ≫
      (simplicialJoinStdIso (n + 1) 0).hom
  let : Mono (simplicialJoinBifunctor.map ((SSet.boundary (n + 1)).ι ×ₘ 𝟙 (Δ[0] : SSet.{u + 1}))) :=
    simplicialJoin_map_mono (SSet.boundary (n + 1)).ι (𝟙 Δ[0])
  let : Mono m := mono_comp _ _
  let : Small.{u} ((Δ[n + 1 + 0 + 1] : SSet.{u + 1}).obj d) := small_stdSimplex_ulift _ d
  exact small_of_injective ((mono_iff_injective (m.app d)).1 inferInstance)

private theorem simplicialOvercategoryChange_comp_inv {K K' C : SSet.{u}}
    (e : K' ≅ K) (p : K ⟶ C) :
    simplicialOvercategoryChange p e.hom (𝟙 C) (by simp) ≫
      simplicialOvercategoryChange (e.hom ≫ p) e.inv (𝟙 C) (by simp) =
      𝟙 (simplicialOvercategory p) := by
  apply (simplicialOvercategoryHomEquiv p _).injective
  apply Subtype.ext
  rw [simplicialOvercategoryHomEquiv_change,
    ← Category.id_comp (simplicialOvercategoryChange p e.hom (𝟙 C) (by simp)),
    simplicialOvercategoryHomEquiv_change, Category.comp_id, Category.comp_id, ← Category.assoc,
    ← CategoryTheory.Functor.map_comp, show (𝟙 (simplicialOvercategory p) ×ₘ e.inv) ≫
      (𝟙 (simplicialOvercategory p) ×ₘ e.hom) = 𝟙 _ from by ext <;> simp,
    CategoryTheory.Functor.map_id, Category.id_comp]

private theorem isLimitDiagram_of_precomp_iso {K K' C : SSet.{u}}
    (e : K' ≅ K) (q : simplicialLeftCone K ⟶ C) (hq : IsLimitDiagram q) :
    IsLimitDiagram (simplicialLeftConeFunctor.map e.hom ≫ q) := by
  let p := simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q
  let p' := e.hom ≫ p
  let φ : simplicialOvercategory p ≅ simplicialOvercategory p' :=
    { hom := simplicialOvercategoryChange p e.hom (𝟙 C) (by simp [p'])
      inv := simplicialOvercategoryChange p' e.inv (𝟙 C) (by simp [p'])
      hom_inv_id := simplicialOvercategoryChange_comp_inv e p
      inv_hom_id := by
        apply (simplicialOvercategoryHomEquiv p' _).injective
        apply Subtype.ext
        rw [simplicialOvercategoryHomEquiv_change,
          ← Category.id_comp (simplicialOvercategoryChange p' e.inv (𝟙 C) (by simp [p'])),
          simplicialOvercategoryHomEquiv_change, Category.comp_id, Category.comp_id, ← Category.assoc,
          ← CategoryTheory.Functor.map_comp, show (𝟙 (simplicialOvercategory p') ×ₘ e.hom) ≫
            (𝟙 (simplicialOvercategory p') ×ₘ e.inv) = 𝟙 _ from by ext <;> simp,
          CategoryTheory.Functor.map_id, Category.id_comp] }
  let c := (simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩
  have hc : IsFinal (simplicialOvercategory p) c :=
    (isInfinityLimit_iff_isLimitDiagram p c).2 (by
      have hv : (simplicialOvercategoryVertexEquiv p c).val = q :=
        congrArg Subtype.val (Equiv.apply_symm_apply _ _)
      rwa [hv])
  have hc' : IsFinal (simplicialOvercategory p') (φ.hom.app (op ⦋0⦌) c) := hc.map_iso φ
  have hval : (simplicialOvercategoryVertexEquiv p' (φ.hom.app (op ⦋0⦌) c)).val =
      simplicialLeftConeFunctor.map e.hom ≫ q := by
    have hy : SSet.yonedaEquiv.symm (φ.hom.app (op ⦋0⦌) c) = SSet.yonedaEquiv.symm c ≫ φ.hom := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [simplicialOvercategoryVertexEquiv_apply_val, hy, simplicialOvercategoryHomEquiv_change,
      ← simplicialOvercategoryVertexEquiv_apply_val, Category.comp_id]
    have hv : (simplicialOvercategoryVertexEquiv p c).val = q :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    rw [hv]; rfl
  have hlim := (isInfinityLimit_iff_isLimitDiagram p' (φ.hom.app (op ⦋0⦌) c)).1 hc'
  rwa [hval] at hlim

/-- In `X.op` (for `X = presheaves A`), every `u`-small diagram admits a limit cone. -/
private theorem exists_limitDiagram_presheaves_op {A : SSet.{u}} {K : SSet.{u + 1}}
    (hK : FunctorToTypes.Small.{u} K) (p : K ⟶ (presheaves A).op) :
    ∃ q : simplicialLeftCone K ⟶ (presheaves A).op,
      simplicialLeftConeDiagram.app K ≫ q = p ∧ IsLimitDiagram q := by
  let : FunctorToTypes.Small.{u} K.op := fun d ↦ hK (op (SimplexCategory.rev.obj d.unop))
  let p' : K.op ⟶ presheaves A :=
    opFunctor.map p ≫ (opFunctorCompOpFunctorIso.app (presheaves A)).hom
  obtain ⟨c0, hc, hcolim⟩ := printedPresheaves_admitsSmallColimits A p'
  let c : simplicialJoin K.op (Δ[0] : SSet.{u + 1}) ⟶ presheaves A := c0
  let eK := (opFunctorCompOpFunctorIso.app K).symm
  let q : simplicialLeftCone K ⟶ (presheaves A).op :=
    simplicialLeftConeFunctor.map eK.hom ≫ oppositeCoconeDiagram c
  have hq_lim : IsLimitDiagram q :=
    isLimitDiagram_of_precomp_iso eK (oppositeCoconeDiagram c)
      ((isColimitDiagram_iff_isLimitDiagram_opposite c).1 hcolim)
  have hq_base : simplicialLeftConeDiagram.app K ≫ q = p := by
    dsimp only [q, eK, Iso.symm_hom]
    have hnat_cone : simplicialLeftConeDiagram.app K ≫
        simplicialLeftConeFunctor.map (opFunctorCompOpFunctorIso.app K).inv =
        (opFunctorCompOpFunctorIso.app K).inv ≫ simplicialLeftConeDiagram.app K.op.op :=
      (simplicialLeftConeDiagram.naturality (opFunctorCompOpFunctorIso.app K).inv).symm
    rw [← Category.assoc, hnat_cone, Category.assoc]
    change (opFunctorCompOpFunctorIso.app K).inv ≫
      (simplicialJoinInr Δ[0] K.op.op ≫ oppositeCoconeDiagram c) = p
    rw [oppositeCoconeDiagram_restrict]
    have hc' : simplicialJoinInl K.op (Δ[0] : SSet.{u + 1}) ≫ c = p' := hc
    rw [hc']
    dsimp only [p']
    rw [opFunctor.map_comp, ← Category.assoc]
    have hnat := (opFunctorCompOpFunctorIso.{u + 1}).inv.naturality p
    change p ≫ (opFunctorCompOpFunctorIso.app (presheaves A).op).inv =
      (opFunctorCompOpFunctorIso.app K).inv ≫ opFunctor.map (opFunctor.map p) at hnat
    rw [← hnat, Category.assoc]
    have hid : (opFunctorCompOpFunctorIso.app (presheaves A).op).inv ≫
        opFunctor.map (opFunctorCompOpFunctorIso.app (presheaves A)).hom = 𝟙 (presheaves A).op := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    rw [hid, Category.comp_id]
  exact ⟨q, hq_base, hq_lim⟩

private theorem opEdge_src {X : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ X) :
    X.op.δ 1 (SSet.yonedaEquiv (edgeOp f)) = opObjEquiv.symm (edgeTarget f) := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp,
    SSet.yonedaEquiv_const]
  change (edgeOp f).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = _
  rw [edgeOp, NatTrans.comp_app, types_comp_apply]
  have h0 : (stdSimplex.opIso ⦋1⦌).inv.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 1) := by
    apply opObjEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
  rw [h0]; rfl

private theorem opEdge_tgt {X : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ X) :
    X.op.δ 0 (SSet.yonedaEquiv (edgeOp f)) = opObjEquiv.symm (edgeSource f) := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp,
    SSet.yonedaEquiv_const]
  change (edgeOp f).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = _
  rw [edgeOp, NatTrans.comp_app, types_comp_apply]
  have h1 : (stdSimplex.opIso ⦋1⦌).inv.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0) := by
    apply opObjEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
  rw [h1]; rfl

private def opEdgeOf {X : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ X) :
    Edge (opObjEquiv.symm (edgeTarget f)) (opObjEquiv.symm (edgeSource f)) :=
  Edge.mk (SSet.yonedaEquiv (edgeOp f)) (opEdge_src f) (opEdge_tgt f)

/-- Data of the `(n + 1)`-st sphere cotensor of `overcategoryVertex (opEdgeOf f)` in
`(presheaves A).op_{/op(edgeSource f)}`. -/
private structure SphereCotensorData {A : SSet.{u}}
    (f : (Δ[1] : SSet.{u + 1}) ⟶ presheaves A) (n : ℕ) where
  q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      simplicialOvercategory (SSet.const (opObjEquiv.symm (edgeSource f)) :
        (Δ[0] : SSet.{u + 1}) ⟶ (presheaves A).op)
  κ : simplicialJoin (Δ[1] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      simplicialOvercategory (SSet.const (opObjEquiv.symm (edgeSource f)) :
        (Δ[0] : SSet.{u + 1}) ⟶ (presheaves A).op)
  hconst : IsConstantConeMorphism (overcategoryVertex (opEdgeOf f)) q κ
  hlim : IsLimitDiagram q

private def chooseSphereCotensorData {A : SSet.{u}}
    (f : (Δ[1] : SSet.{u + 1}) ⟶ presheaves A) (n : ℕ) :
    SphereCotensorData f n := by
  let : (presheaves A).op.Quasicategory := quasicategory_op
  let p : (Δ[0] : SSet.{u + 1}) ⟶ (presheaves A).op :=
    SSet.const (opObjEquiv.symm (edgeSource f))
  let D := simplicialOvercategory p
  let : D.Quasicategory := quasicategory_simplicialOvercategory p
  let v : D _⦋0⦌ := overcategoryVertex (opEdgeOf f)
  let k : (∂Δ[n + 1] : SSet.{u + 1}) ⟶ D := SSet.const v
  let r_ex := exists_limitDiagram_presheaves_op (small_boundary_rightCone n)
    (overcategoryJoinDiagram p k)
  let q_ex := exists_limitDiagram_overcategory p k r_ex.choose_spec.1 r_ex.choose_spec.2
  let κ_ex := q_ex.choose_spec.2.2.exists_isConstantConeMorphism q_ex.choose_spec.1
  exact ⟨q_ex.choose, κ_ex.choose, κ_ex.choose_spec, q_ex.choose_spec.2.2⟩

/-- Convert an edge in `X.op` back to an edge in `X`. -/
private def unopEdge {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X.op) : (Δ[1] : SSet.{u}) ⟶ X :=
  edgeOp e ≫ (opFunctorCompOpFunctorIso.app X).hom

private theorem edgeOp_unopEdge {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X.op) :
    edgeOp (unopEdge e) = e := by
  unfold unopEdge
  have h : edgeOp (edgeOp e ≫ (opFunctorCompOpFunctorIso.app X).hom) =
      edgeOp (edgeOp e) ≫ (opFunctorCompOpFunctorIso.app X.op).hom := by
    rw [edgeOp, Functor.map_comp, ← Category.assoc]; rfl
  rw [h]
  exact edgeOp_edgeOp e

private theorem unopEdge_edgeOp {X : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ X) :
    unopEdge (edgeOp f) = f :=
  edgeOp_edgeOp f

/-- The family of sphere-cotensor lifting arrows associated to `f : Δ[1] ⟶ presheaves A`:
- at `n = 0`, it is `f` itself;
- at `n + 1`, it is the opposite of the constant-cone edge `v ⟶ v ^ ∂Δ[n + 1]` in
  `(presheaves A).op_{/op(edgeSource f)}` projected to `(presheaves A).op`. -/
def sphereLiftArrow {A : SSet.{u}} (f : (Δ[1] : SSet.{u + 1}) ⟶ presheaves A) (n : ℕ) :
    (Δ[1] : SSet.{u + 1}) ⟶ presheaves A :=
  match n with
  | 0 => f
  | n + 1 =>
    let d := chooseSphereCotensorData f n
    let π := simplicialOvercategoryProjection
      (SSet.const (opObjEquiv.symm (edgeSource f)) : (Δ[0] : SSet.{u + 1}) ⟶ (presheaves A).op)
    unopEdge (SSet.yonedaEquiv.symm (d.hconst.apexEdge.map π).edge)

/-- Canonical isomorphism `(X.op_{/op x}).op ≅ X_{x/}` and its action on undercategory edges. -/
private noncomputable def overOpToUnderIso {X : SSet.{u}} (x : X _⦋0⦌) :
    (simplicialOvercategory (SSet.const (opObjEquiv.symm x) : (Δ[0] : SSet.{u}) ⟶ X.op)).op ≅
      simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) := by
  let pOp : (Δ[0] : SSet.{u}) ⟶ X.op := SSet.const (opObjEquiv.symm x)
  let pX : (Δ[0] : SSet.{u}) ⟶ X := SSet.const x
  have hcompat : (stdSimplex.opIso.{u} ⦋0⦌).inv ≫ opFunctor.map pOp ≫
      (opFunctorCompOpFunctorIso.app X).hom = pX := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, ← Category.assoc, SSet.yonedaEquiv_comp]
    change opObjEquiv (pOp.app (op ⦋0⦌) (opObjEquiv (SSet.yonedaEquiv (stdSimplex.opIso ⦋0⦌).inv))) = x
    rw [const_app_zero, Equiv.apply_symm_apply]
  have hcompat_inv : (stdSimplex.opIso.{u} ⦋0⦌).hom ≫ pX ≫
      (opFunctorCompOpFunctorIso.app X).inv = opFunctor.map pOp := by
    rw [← hcompat, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  exact simplicialOvercategoryOpIso pOp ≪≫
    { hom := simplicialUndercategoryChange (opFunctor.map pOp)
        (stdSimplex.opIso ⦋0⦌).inv (opFunctorCompOpFunctorIso.app X).hom hcompat
      inv := simplicialUndercategoryChange pX
        (stdSimplex.opIso ⦋0⦌).hom (opFunctorCompOpFunctorIso.app X).inv hcompat_inv
      hom_inv_id := by
        apply (simplicialUndercategoryHomEquiv (opFunctor.map pOp) _).injective
        apply Subtype.ext
        rw [simplicialUndercategoryHomEquiv_change,
          ← Category.id_comp (simplicialUndercategoryChange (opFunctor.map pOp) _ _ _),
          simplicialUndercategoryHomEquiv_change, Category.assoc, Category.assoc,
          Iso.hom_inv_id, Category.comp_id, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
          show ((stdSimplex.opIso ⦋0⦌).hom ×ₘ 𝟙 _) ≫
            ((stdSimplex.opIso ⦋0⦌).inv ×ₘ 𝟙 _) = 𝟙 _ from by ext <;> simp,
          CategoryTheory.Functor.map_id, Category.id_comp]
      inv_hom_id := by
        apply (simplicialUndercategoryHomEquiv pX _).injective
        apply Subtype.ext
        rw [simplicialUndercategoryHomEquiv_change,
          ← Category.id_comp (simplicialUndercategoryChange pX _ _ _),
          simplicialUndercategoryHomEquiv_change, Category.assoc, Category.assoc,
          Iso.inv_hom_id, Category.comp_id, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
          show ((stdSimplex.opIso ⦋0⦌).inv ×ₘ 𝟙 _) ≫
            ((stdSimplex.opIso ⦋0⦌).hom ×ₘ 𝟙 _) = 𝟙 _ from by ext; simp,
          CategoryTheory.Functor.map_id, Category.id_comp] }

private theorem op_delta0_eval {w : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}).op} :
    stdSimplex.obj₀Equiv (opObjEquiv (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ w))) =
      (opObjEquiv (SSet.yonedaEquiv w)) (0 : Fin 2) := by
  rw [stdSimplex.yonedaEquiv_δ_comp]; rfl

private theorem op_delta1_eval {w : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}).op} :
    stdSimplex.obj₀Equiv (opObjEquiv (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ w))) =
      (opObjEquiv (SSet.yonedaEquiv w)) (1 : Fin 2) := by
  rw [stdSimplex.yonedaEquiv_δ_comp]; rfl

private theorem eq_of_δ0_δ1_op {u v : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}).op}
    (hδ0 : stdSimplex.δ (0 : Fin 2) ≫ u = stdSimplex.δ (0 : Fin 2) ≫ v)
    (hδ1 : stdSimplex.δ (1 : Fin 2) ≫ u = stdSimplex.δ (1 : Fin 2) ≫ v) :
    u = v := by
  apply SSet.yonedaEquiv.injective
  apply opObjEquiv.injective
  apply stdSimplex.ext; intro j; fin_cases j
  · exact op_delta0_eval.symm.trans
      ((congrArg (fun f ↦ stdSimplex.obj₀Equiv (opObjEquiv (SSet.yonedaEquiv f))) hδ0).trans
        op_delta0_eval)
  · exact op_delta1_eval.symm.trans
      ((congrArg (fun f ↦ stdSimplex.obj₀Equiv (opObjEquiv (SSet.yonedaEquiv f))) hδ1).trans
        op_delta1_eval)

private theorem simplicialJoinStdIso_zero_zero_op :
    (simplicialJoinStdIso.{u} 0 0).hom ≫
      (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (simplicialJoinStdIso 0 0).inv =
      simplicialJoinBifunctor.map ((stdSimplex.opIso ⦋0⦌).inv ×ₘ (stdSimplex.opIso ⦋0⦌).inv) ≫
        (simplicialJoinOpIso (Δ[0] : SSet.{u}) Δ[0]).inv := by
  rw [← Iso.eq_inv_comp]
  change (stdSimplex.opIso ⦋1⦌).inv ≫ (opFunctor.mapIso (simplicialJoinStdIso 0 0)).inv = _
  rw [Iso.comp_inv_eq]
  apply eq_of_δ0_δ1_op
  · rw [δ_comp_opIso_inv (0 : Fin 2), show (0 : Fin 2).rev = 1 from rfl,
      ← Category.assoc, ← Category.assoc, ← Category.assoc, δ₀_comp_joinStdIso_0_0_inv,
      simplicialJoinInr_naturality, Category.assoc, Category.assoc]
    refine congrArg ((stdSimplex.opIso ⦋0⦌).inv ≫ ·) ?_
    rw [← Category.assoc]
    have hInr : simplicialJoinInr (Δ[0] : SSet.{u}).op Δ[0].op ≫
        (simplicialJoinOpIso (Δ[0] : SSet.{u}) Δ[0]).inv =
        opFunctor.map (simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0]) :=
      (Iso.comp_inv_eq _).2 (simplicialJoinOpIso_inl (Δ[0] : SSet.{u}) Δ[0]).symm
    rw [hInr]
    change opFunctor.map (stdSimplex.δ 1) =
      opFunctor.map (simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0]) ≫
        opFunctor.map (simplicialJoinStdIso 0 0).hom
    rw [← opFunctor.map_comp,
      show simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
        stdSimplex.δ (1 : Fin 2) from
        LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl]
  · rw [δ_comp_opIso_inv (1 : Fin 2), show (1 : Fin 2).rev = 0 from rfl,
      ← Category.assoc, ← Category.assoc, ← Category.assoc, δ₁_comp_joinStdIso_0_0_inv,
      simplicialJoinInl_naturality, Category.assoc, Category.assoc]
    refine congrArg ((stdSimplex.opIso ⦋0⦌).inv ≫ ·) ?_
    rw [← Category.assoc]
    have hInl : simplicialJoinInl (Δ[0] : SSet.{u}).op Δ[0].op ≫
        (simplicialJoinOpIso (Δ[0] : SSet.{u}) Δ[0]).inv =
        opFunctor.map (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0]) :=
      (Iso.comp_inv_eq _).2 (simplicialJoinOpIso_inr (Δ[0] : SSet.{u}) Δ[0]).symm
    rw [hInl]
    change opFunctor.map (stdSimplex.δ 0) =
      opFunctor.map (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0]) ≫
        opFunctor.map (simplicialJoinStdIso 0 0).hom
    rw [← opFunctor.map_comp,
      show simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
        stdSimplex.δ (0 : Fin 2) from
        LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr]

private theorem undercategoryEdge_overOpToUnderIso {X : SSet.{u}} (x : X _⦋0⦌)
    (v : (simplicialOvercategory (SSet.const (opObjEquiv.symm x) : (Δ[0] : SSet.{u}) ⟶ X.op)) _⦋0⦌) :
    LocalEquivalences.undercategoryEdge ((overOpToUnderIso x).hom.app (op ⦋0⦌) (opObjEquiv.symm v)) =
      unopEdge ((simplicialJoinStdIso 0 0).inv ≫
        (simplicialOvercategoryVertexEquiv (SSet.const (opObjEquiv.symm x)) v).val) := by
  let pOp : (Δ[0] : SSet.{u}) ⟶ X.op := SSet.const (opObjEquiv.symm x)
  unfold LocalEquivalences.undercategoryEdge
  change (simplicialJoinStdIso 0 0).inv ≫ _ = _
  have hv1 : SSet.yonedaEquiv.symm ((overOpToUnderIso x).hom.app (op ⦋0⦌) (opObjEquiv.symm v)) =
      (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (SSet.yonedaEquiv.symm v) ≫
        (overOpToUnderIso x).hom := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp, yonedaEquiv_map_op,
      Equiv.apply_symm_apply]
  rw [simplicialUndercategoryVertexEquiv_apply_val, hv1]
  dsimp only [overOpToUnderIso, Iso.trans_hom]
  rw [← Category.assoc, ← Category.assoc, simplicialUndercategoryHomEquiv_change,
    ← Category.assoc, simplicialUndercategoryHomEquiv_naturality]
  have hsplit : (𝟙 (opFunctor.obj (Δ[0] : SSet.{u})) ×ₘ
      ((stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (SSet.yonedaEquiv.symm v))) =
      (𝟙 (opFunctor.obj Δ[0]) ×ₘ (stdSimplex.opIso ⦋0⦌).inv) ≫
        (𝟙 (opFunctor.obj Δ[0]) ×ₘ opFunctor.map (SSet.yonedaEquiv.symm v)) := by
    ext <;> simp
  rw [hsplit, CategoryTheory.Functor.map_comp,
    Category.assoc (simplicialJoinBifunctor.map (𝟙 (opFunctor.obj Δ[0]) ×ₘ (stdSimplex.opIso ⦋0⦌).inv)),
    ← simplicialUndercategoryHomEquiv_naturality, simplicialOvercategoryOpIso_homEquiv,
    ← simplicialOvercategoryVertexEquiv_apply_val]
  dsimp only [unopEdge, edgeOp]
  rw [opFunctor.map_comp, ← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ (opFunctorCompOpFunctorIso.app X).hom) ?_
  have hL : (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map ((stdSimplex.opIso ⦋0⦌).inv ×ₘ 𝟙 Δ[0]) ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}).op ×ₘ (stdSimplex.opIso ⦋0⦌).inv) ≫
      (simplicialJoinOpIso (Δ[0] : SSet.{u}) Δ[0]).inv =
      (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (simplicialJoinStdIso 0 0).inv := by
    have h2 : simplicialJoinBifunctor.map ((stdSimplex.opIso ⦋0⦌).inv ×ₘ (stdSimplex.opIso ⦋0⦌).inv) =
        simplicialJoinBifunctor.map ((stdSimplex.opIso ⦋0⦌).inv ×ₘ 𝟙 Δ[0]) ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}).op ×ₘ (stdSimplex.opIso ⦋0⦌).inv) := by
      rw [← CategoryTheory.Functor.map_comp, prod_comp, Category.comp_id, Category.id_comp]
    rw [← Category.assoc (simplicialJoinBifunctor.map _), ← h2, ← simplicialJoinStdIso_zero_zero_op,
      Iso.inv_hom_id_assoc]
  rw [← hL]
  simp only [Category.assoc]

/-- Every sphere-cotensor lifting arrow `sphereLiftArrow f n` belongs to the strongly saturated
closure of `S` whenever `f ∈ S`. -/
theorem sphereLiftArrow_mem_stronglySaturatedClosure {A : SSet.{u}}
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ presheaves A)}
    {f : (Δ[1] : SSet.{u + 1}) ⟶ presheaves A} (hf : f ∈ S) (n : ℕ) :
    sphereLiftArrow f n ∈ stronglySaturatedClosure.{u + 1, u} S := by
  let W := stronglySaturatedClosure.{u + 1, u} S
  have hW : LocalEquivalences.IsStronglySaturated.{u + 1, u} W :=
    isStronglySaturated_stronglySaturatedClosure S
  cases n with
  | zero => exact subset_stronglySaturatedClosure S hf
  | succ n =>
    let X := presheaves A
    let : X.op.Quasicategory := quasicategory_op
    let d := chooseSphereCotensorData f n
    let x := edgeSource f
    let pOp : (Δ[0] : SSet.{u + 1}) ⟶ X.op := SSet.const (opObjEquiv.symm x)
    let pX : (Δ[0] : SSet.{u + 1}) ⟶ X := SSet.const x
    let D := simplicialOvercategory pOp
    let : D.Quasicategory := quasicategory_simplicialOvercategory pOp
    let : D.op.Quasicategory := quasicategory_op
    let : (simplicialUndercategory pX).Quasicategory := quasicategory_simplicialUndercategory pX
    let π := simplicialOvercategoryProjection pOp
    let eD : (Δ[1] : SSet.{u + 1}) ⟶ D := SSet.yonedaEquiv.symm d.hconst.apexEdge.edge
    let σOp : (Δ[2] : SSet.{u + 1}) ⟶ X.op :=
      (simplicialJoinStdIso 1 0).inv ≫ (simplicialOvercategoryHomEquiv pOp Δ[1] eD).val
    let σ : (Δ[2] : SSet.{u + 1}) ⟶ X :=
      (stdSimplex.opIso ⦋2⦌).inv ≫ opFunctor.map σOp ≫ (opFunctorCompOpFunctorIso.app X).hom
    have hδ0 : stdSimplex.δ (0 : Fin 3) ≫ σ = sphereLiftArrow f (n + 1) := by
      have hface : stdSimplex.δ (2 : Fin 3) ≫ σOp = eD ≫ π := by
        dsimp only [σOp]
        rw [← Category.assoc, δ₂_comp_joinStdIso_1_0_inv, ← simplicialOvercategoryProjection_homEquiv]
      dsimp only [σ, sphereLiftArrow, unopEdge, edgeOp]
      rw [← Category.assoc, δ_comp_opIso_inv (0 : Fin 3), Category.assoc,
        ← opFunctor.map_comp_assoc, show (0 : Fin 3).rev = 2 from rfl, hface, Category.assoc]
      refine congrArg ((stdSimplex.opIso ⦋1⦌).inv ≫ · ≫ (opFunctorCompOpFunctorIso.app X).hom)
        (congrArg opFunctor.map ?_)
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl
    have hδ1 : stdSimplex.δ (1 : Fin 3) ≫ σ = f := by
      have hface : stdSimplex.δ (1 : Fin 3) ≫ σOp = edgeOp f := by
        dsimp only [σOp]
        rw [← Category.assoc, show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl,
          δ_castSucc_comp_joinStdIso_1_0_inv, Category.assoc,
          ← simplicialOvercategoryHomEquiv_naturality]
        have hv : stdSimplex.δ (1 : Fin 2) ≫ eD = SSet.const (overcategoryVertex (opEdgeOf f)) := by
          dsimp only [eD]
          rw [d.hconst.apexEdge.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
        rw [hv, ← SSet.yonedaEquiv_symm_zero, ← simplicialOvercategoryVertexEquiv_apply_val,
          simplicialOvercategoryVertexEquiv_overcategoryVertex, Iso.inv_hom_id_assoc]
        exact Equiv.symm_apply_apply _ _
      dsimp only [σ]
      rw [← Category.assoc, δ_comp_opIso_inv (1 : Fin 3), Category.assoc,
        ← opFunctor.map_comp_assoc, show (1 : Fin 3).rev = 1 from rfl, hface]
      exact unopEdge_edgeOp f
    have hδ2_mem : stdSimplex.δ (2 : Fin 3) ≫ σ ∈ W := by
      let eD_to_under : D.op ≅ simplicialUndercategory pX := overOpToUnderIso x
      let qX : simplicialRightCone (∂Δ[n + 1] : SSet.{u + 1}).op ⟶ simplicialUndercategory pX :=
        oppositeLimitConeDiagram d.q ≫ eD_to_under.hom
      have hqX_colim : IsColimitDiagram qX :=
        (isColimitDiagram_comp_iff_of_categoricalEquivalences
          (categoricalEquivalences.of_isIso eD_to_under.hom) (oppositeLimitConeDiagram d.q)).2
          ((isLimitDiagram_iff_isColimitDiagram_opposite d.q).1 d.hlim)
      have hInitX : HasInitialObject X :=
        hasInitialObject_of_admitsSmallColimits (printedPresheaves_admitsSmallColimits A)
      have hKsmall : FunctorToTypes.Small.{u} (∂Δ[n + 1] : SSet.{u + 1}).op :=
        fun m ↦ small_boundary (n + 1) (op (SimplexCategory.rev.obj m.unop))
      have hApex_mem := hW.undercategory_colimit hInitX hKsmall qX hqX_colim (fun k ↦ by
        have hdiag : simplicialRightConeDiagram.app (∂Δ[n + 1] : SSet.{u + 1}).op ≫ qX =
            opFunctor.map (simplicialLeftConeDiagram.app (∂Δ[n + 1] : SSet.{u + 1}) ≫ d.q) ≫
              eD_to_under.hom := by
          dsimp only [qX]
          rw [← Category.assoc, oppositeLimitConeDiagram, ← Category.assoc,
            simplicialLeftConeOpIso_inv_diagram, opFunctor.map_comp]
        rw [hdiag]
        have hbase : simplicialLeftConeDiagram.app (∂Δ[n + 1] : SSet.{u + 1}) ≫ d.q =
            SSet.const (overcategoryVertex (opEdgeOf f)) := d.hconst.inr_comp_target
        rw [hbase]
        have hv : (opFunctor.map (SSet.const (overcategoryVertex (opEdgeOf f))) ≫
            eD_to_under.hom).app (op ⦋0⦌) k =
            eD_to_under.hom.app (op ⦋0⦌) (opObjEquiv.symm (overcategoryVertex (opEdgeOf f))) := by
          rw [NatTrans.comp_app, types_comp_apply]
          congr 1
          apply opObjEquiv.injective; rw [Equiv.apply_symm_apply]
          change (SSet.const (X := (∂Δ[n + 1] : SSet.{u + 1})) (overcategoryVertex (opEdgeOf f))).app
            (op ⦋0⦌) (opObjEquiv k) = _
          rw [SSet.const_app]
          have h0 : (⦋0⦌ : SimplexCategory).const ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
          change (D.map ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0).op) _ = _
          rw [h0]; simp
        change LocalEquivalences.undercategoryEdge
          ((opFunctor.map (SSet.const (overcategoryVertex (opEdgeOf f))) ≫ eD_to_under.hom).app
            (op ⦋0⦌) k) ∈ W
        rw [hv, undercategoryEdge_overOpToUnderIso x,
          simplicialOvercategoryVertexEquiv_overcategoryVertex, Iso.inv_hom_id_assoc]
        have hf_eq : unopEdge (SSet.yonedaEquiv.symm (opEdgeOf f).edge) = f := by
          change unopEdge (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (edgeOp f))) = f
          rw [Equiv.symm_apply_apply]
          exact unopEdge_edgeOp f
        rw [hf_eq]
        exact subset_stronglySaturatedClosure S hf)
      have hApex_eq : LocalEquivalences.undercategoryEdge
          (qX.app (op ⦋0⦌) (simplicialRightConeVertex (∂Δ[n + 1] : SSet.{u + 1}).op)) =
          stdSimplex.δ (2 : Fin 3) ≫ σ := by
        let w : D _⦋0⦌ := SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) _ ≫ d.q)
        have hw_q : qX.app (op ⦋0⦌) (simplicialRightConeVertex (∂Δ[n + 1] : SSet.{u + 1}).op) =
            eD_to_under.hom.app (op ⦋0⦌) (opObjEquiv.symm w) := by
          have hapex_q : simplicialRightConePoint.app (∂Δ[n + 1] : SSet.{u + 1}).op ≫ qX =
              (stdSimplex.opIso ⦋0⦌).inv ≫
                opFunctor.map (simplicialJoinInl (Δ[0] : SSet.{u + 1}) _ ≫ d.q) ≫
                  eD_to_under.hom := by
            have hpt : simplicialRightConePoint.app (∂Δ[n + 1] : SSet.{u + 1}).op ≫
                (simplicialLeftConeOpIso (∂Δ[n + 1] : SSet.{u + 1})).inv =
                (stdSimplex.opIso ⦋0⦌).inv ≫
                  opFunctor.map (simplicialJoinInl (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1})) := by
              rw [Iso.comp_inv_eq, Category.assoc]
              change LeanFormalizations.Quasicategories.simplicialJoinInr
                (∂Δ[n + 1] : SSet.{u + 1}).op Δ[0] =
                (stdSimplex.opIso ⦋0⦌).inv ≫
                  (opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0]
                    (∂Δ[n + 1] : SSet.{u + 1})) ≫
                    (simplicialJoinOpIso Δ[0] _).hom) ≫
                    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
                      (𝟙 _ ×ₘ (stdSimplex.opIso ⦋0⦌).hom)
              rw [simplicialJoinOpIso_inl,
                LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
                ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
            dsimp only [qX, oppositeLimitConeDiagram]
            rw [← Category.assoc, ← Category.assoc, hpt, Category.assoc, Category.assoc,
              ← opFunctor.map_comp_assoc]
          have hq_inl : simplicialJoinInl (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ≫ d.q =
              SSet.const w :=
            (Equiv.symm_apply_apply _ _).symm.trans (SSet.yonedaEquiv_symm_zero w)
          rw [hq_inl] at hapex_q
          have hy := congrArg SSet.yonedaEquiv hapex_q
          rw [SSet.yonedaEquiv_comp] at hy
          dsimp only [simplicialRightConeVertex]
          rw [hy, ← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
          congr 1
          apply opObjEquiv.injective; rw [Equiv.apply_symm_apply]
          exact const_app_zero w (opObjEquiv (SSet.yonedaEquiv (stdSimplex.opIso ⦋0⦌).inv))
        rw [hw_q, undercategoryEdge_overOpToUnderIso x]
        have hface : stdSimplex.δ (0 : Fin 3) ≫ σOp =
            (simplicialJoinStdIso 0 0).inv ≫ (simplicialOvercategoryVertexEquiv pOp w).val := by
          dsimp only [σOp]
          rw [← Category.assoc, show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,
            δ_castSucc_comp_joinStdIso_1_0_inv, Category.assoc,
            ← simplicialOvercategoryHomEquiv_naturality]
          have hv : stdSimplex.δ (0 : Fin 2) ≫ eD = SSet.const w := by
            dsimp only [eD, w]
            rw [d.hconst.apexEdge.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
          rw [hv, ← SSet.yonedaEquiv_symm_zero, ← simplicialOvercategoryVertexEquiv_apply_val]
        symm
        dsimp only [σ, unopEdge, edgeOp]
        rw [← Category.assoc, δ_comp_opIso_inv (2 : Fin 3), Category.assoc,
          ← opFunctor.map_comp_assoc, show (2 : Fin 3).rev = 0 from rfl, hface, Category.assoc]
      rwa [hApex_eq] at hApex_mem
    have h23 := (hW.twoOfThree σ).2.1 hδ2_mem (hδ1.symm ▸ subset_stronglySaturatedClosure S hf)
    rwa [hδ0] at h23

/-- Helper: if every `rightMappingSpace d (overcategoryVertex (opEdgeOf f))` over `V` is a
contractible Kan complex in `(presheaves A).op_{/op(edgeSource f)}`, then
`cartesianEdgeFiberSquareTop (edgeOp f) (SSet.const V)` is a trivial Kan fibration. -/
private theorem trivialKanFibrations_cartesianEdgeFiberSquareTop_of_sliceFibers {X : SSet.{u}}
    [X.Quasicategory] (f : (Δ[1] : SSet.{u}) ⟶ X) (V : X.op _⦋0⦌)
    (htriv_right : ∀ d : (simplicialOvercategory (SSet.const (opObjEquiv.symm (edgeSource f)) :
        (Δ[0] : SSet.{u}) ⟶ X.op)) _⦋0⦌,
      (simplicialOvercategoryProjection _).app (op ⦋0⦌) d = V →
      trivialKanFibrations (terminal.from (rightMappingSpace d (overcategoryVertex (opEdgeOf f))))) :
    trivialKanFibrations (cartesianEdgeFiberSquareTop (edgeOp f) (SSet.const V)) := by
  let C := X.op
  let : C.Quasicategory := quasicategory_op
  let s : Edge (opObjEquiv.symm (edgeTarget f)) (opObjEquiv.symm (edgeSource f)) := opEdgeOf f
  let pOp : (Δ[0] : SSet.{u}) ⟶ C := SSet.const (opObjEquiv.symm (edgeSource f))
  let D := simplicialOvercategory pOp
  let : D.Quasicategory := quasicategory_simplicialOvercategory pOp
  let π := simplicialOvercategoryProjection pOp
  let r₀ := cartesianEdgeFiberSquareTop (edgeOp f) (SSet.const V)
  have hr₀_rf : rightFibrations r₀ :=
    (isRightFibration_iff_rightFibrations _).1
      (isRightFibration_simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2)) rfl _)
  have hδ0_eq : stdSimplex.δ (0 : Fin 2) ≫ edgeOp f = pOp := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const]
    exact opEdge_tgt f
  let e_tgt : simplicialOvercategory (stdSimplex.δ (0 : Fin 2) ≫ edgeOp f) ≅ D :=
    eqToIso (congrArg simplicialOvercategory hδ0_eq)
  let k : (Δ[0] : SSet.{u}) ⟶ D := SSet.const (overcategoryVertex s)
  have hk_diag : overcategoryJoinDiagram pOp k = (simplicialJoinStdIso 0 0).hom ≫ edgeOp f := by
    change (simplicialOvercategoryHomEquiv pOp Δ[0] (SSet.const (overcategoryVertex s))).val = _
    rw [← SSet.yonedaEquiv_symm_zero, ← simplicialOvercategoryVertexEquiv_apply_val,
      simplicialOvercategoryVertexEquiv_overcategoryVertex]
    change (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv (edgeOp f)) = _
    rw [Equiv.symm_apply_apply]
  let e_src : simplicialOvercategory k ≅ simplicialOvercategory (edgeOp f) :=
    iteratedOvercategoryJoinIso pOp k ≪≫
      eqToIso (congrArg simplicialOvercategory hk_diag) ≪≫
        { hom := simplicialOvercategoryChange ((simplicialJoinStdIso 0 0).hom ≫ edgeOp f)
            (simplicialJoinStdIso 0 0).inv (𝟙 C) (by simp [C])
          inv := simplicialOvercategoryChange (edgeOp f)
            (simplicialJoinStdIso 0 0).hom (𝟙 C) (by simp [C])
          hom_inv_id := by
            apply (simplicialOvercategoryHomEquiv ((simplicialJoinStdIso 0 0).hom ≫ edgeOp f) _).injective
            apply Subtype.ext
            rw [simplicialOvercategoryHomEquiv_change,
              ← Category.id_comp (simplicialOvercategoryChange
                ((simplicialJoinStdIso 0 0).hom ≫ edgeOp f) _ _ _),
              simplicialOvercategoryHomEquiv_change, Category.comp_id, Category.comp_id,
              ← Category.assoc, ← CategoryTheory.Functor.map_comp,
              show (𝟙 (simplicialOvercategory ((simplicialJoinStdIso 0 0).hom ≫ edgeOp f)) ×ₘ
                  (simplicialJoinStdIso 0 0).hom) ≫
                (𝟙 (simplicialOvercategory ((simplicialJoinStdIso 0 0).hom ≫ edgeOp f)) ×ₘ
                  (simplicialJoinStdIso 0 0).inv) = 𝟙 _ from by
                ext <;> simp,
              CategoryTheory.Functor.map_id, Category.id_comp]
          inv_hom_id := by
            apply (simplicialOvercategoryHomEquiv (edgeOp f) _).injective
            apply Subtype.ext
            rw [simplicialOvercategoryHomEquiv_change,
              ← Category.id_comp (simplicialOvercategoryChange (edgeOp f) _ _ _),
              simplicialOvercategoryHomEquiv_change, Category.comp_id, Category.comp_id,
              ← Category.assoc, ← CategoryTheory.Functor.map_comp,
              show (𝟙 (simplicialOvercategory (edgeOp f)) ×ₘ (simplicialJoinStdIso 0 0).inv) ≫
                (𝟙 (simplicialOvercategory (edgeOp f)) ×ₘ (simplicialJoinStdIso 0 0).hom) = 𝟙 _ from by
                ext <;> simp,
              CategoryTheory.Functor.map_id, Category.id_comp] }
  have hsq : e_src.hom ≫ simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) rfl ≫
      e_tgt.hom = simplicialOvercategoryProjection k := by
    apply (simplicialOvercategoryHomEquiv pOp _).injective
    apply Subtype.ext
    have hproj_eq : ∀ {T : SSet.{u}} (g : T ⟶ simplicialOvercategory k),
        overcategoryJoinDiagram pOp (g ≫ simplicialOvercategoryProjection k) =
          simplicialJoinBifunctor.map (𝟙 T ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
            overcategoryJoinDiagram (edgeOp f) (g ≫ e_src.hom) := by
      intro T g
      have h1 : overcategoryJoinDiagram (edgeOp f) (g ≫ e_src.hom) =
          simplicialJoinBifunctor.map (𝟙 T ×ₘ (simplicialJoinStdIso 0 0).inv) ≫
            (simplicialJoinAssociator T Δ[0] Δ[0]).inv ≫
              overcategoryJoinDiagram pOp (overcategoryJoinDiagram k g) := by
        dsimp only [e_src, Iso.trans_hom]
        rw [← Category.assoc, ← Category.assoc]
        have hchg := simplicialOvercategoryHomEquiv_change (r := edgeOp f)
          ((simplicialJoinStdIso 0 0).hom ≫ edgeOp f) (simplicialJoinStdIso 0 0).inv (𝟙 C)
          (by simp [C]) (g ≫ (iteratedOvercategoryJoinIso pOp k).hom ≫
            (eqToIso (congrArg simplicialOvercategory hk_diag)).hom)
        change (simplicialOvercategoryHomEquiv (edgeOp f) T _).val = _
        rw [Category.assoc g, hchg, Category.comp_id]
        have heq_aux : ∀ {q₁ q₂ : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ C} (h : q₁ = q₂)
            (u : T ⟶ simplicialOvercategory q₁),
            (simplicialOvercategoryHomEquiv q₂ T
              (u ≫ (eqToIso (congrArg simplicialOvercategory h)).hom)).val =
              overcategoryJoinDiagram q₁ u := by
          rintro q _ rfl u; simp [overcategoryJoinDiagram]
        have heq := heq_aux hk_diag (g ≫ (iteratedOvercategoryJoinIso pOp k).hom)
        rw [Category.assoc g] at heq
        rw [heq, overcategoryJoinDiagram_iteratedOvercategoryJoinIso]
      rw [h1, ← Category.assoc, ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp,
        δ₀_comp_joinStdIso_0_0_inv]
      have hassoc : simplicialJoinBifunctor.map (𝟙 T ×ₘ simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0]) ≫
          (simplicialJoinAssociator T Δ[0] Δ[0]).inv =
          simplicialJoinBifunctor.map (simplicialJoinInl T Δ[0] ×ₘ 𝟙 Δ[0]) := by
        rw [Iso.comp_inv_eq]
        exact (simplicialJoinMapInl_comp_associator T Δ[0] Δ[0]).symm
      rw [hassoc, ← overcategoryJoinDiagram_comp, simplicialJoinInl_overcategoryJoinDiagram]
    have hcomm := hproj_eq (𝟙 (simplicialOvercategory k))
    rw [Category.id_comp, Category.id_comp] at hcomm
    change overcategoryJoinDiagram pOp (e_src.hom ≫
      simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) rfl ≫ e_tgt.hom) = _
    have he_tgt : ∀ {T : SSet.{u}} (u : T ⟶ simplicialOvercategory (stdSimplex.δ (0 : Fin 2) ≫ edgeOp f)),
        overcategoryJoinDiagram pOp (u ≫ e_tgt.hom) =
          overcategoryJoinDiagram (stdSimplex.δ (0 : Fin 2) ≫ edgeOp f) u := by
      intro T u
      generalize h : (stdSimplex.δ (0 : Fin 2) ≫ edgeOp f) = q at hδ0_eq e_tgt u ⊢
      subst hδ0_eq; simp [e_tgt]
    rw [← Category.assoc, he_tgt]
    dsimp only [overcategoryJoinDiagram]
    rw [simplicialOvercategoryHomEquiv_restrict]
    exact hcomm.symm
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  refine rlp_monomorphisms_of_rightFibrations_of_trivial_vertexFibers r₀ hr₀_rf fun t ↦ ?_
  let t_D : (Δ[0] : SSet.{u}) ⟶ D := t ≫ pullback.fst _ _ ≫ e_tgt.hom
  let d : D _⦋0⦌ := SSet.yonedaEquiv t_D
  have hd_eq : t_D = SSet.const d := (Equiv.symm_apply_apply _ _).symm.trans (SSet.yonedaEquiv_symm_zero d)
  have hd_π : π.app (op ⦋0⦌) d = V := by
    have h1 : t_D ≫ π = SSet.const V := by
      dsimp only [t_D]
      have hp_eq : ∀ {q₁ q₂ : (Δ[0] : SSet.{u}) ⟶ C} (h : q₁ = q₂),
          (eqToIso (congrArg simplicialOvercategory h)).hom ≫
            simplicialOvercategoryProjection q₂ = simplicialOvercategoryProjection q₁ := by
        rintro q _ rfl; simp
      rw [Category.assoc, Category.assoc, hp_eq hδ0_eq, pullback.condition, SSet.comp_const]
      exact SSet.comp_const t V
    have h2 := congrArg SSet.yonedaEquiv h1
    rwa [hd_eq, SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h2
  have hpb_r₀ : IsPullback (pullback.fst (simplicialOvercategoryProjection (edgeOp f)) (SSet.const V))
      r₀ (simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) rfl)
      (pullback.fst (simplicialOvercategoryProjection (stdSimplex.δ (0 : Fin 2) ≫ edgeOp f)) (SSet.const V)) := by
    have hbig : IsPullback (pullback.fst (simplicialOvercategoryProjection (edgeOp f)) (SSet.const V))
        (r₀ ≫ pullback.snd (simplicialOvercategoryProjection (stdSimplex.δ (0 : Fin 2) ≫ edgeOp f)) (SSet.const V))
        (simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) rfl ≫
          simplicialOvercategoryProjection (stdSimplex.δ (0 : Fin 2) ≫ edgeOp f))
        (SSet.const V) := by
      have hr_snd : r₀ ≫ pullback.snd (simplicialOvercategoryProjection (stdSimplex.δ (0 : Fin 2) ≫ edgeOp f)) (SSet.const V) =
          pullback.snd (simplicialOvercategoryProjection (edgeOp f)) (SSet.const V) :=
        simplicialOvercategoryFiberRestrict_snd (stdSimplex.δ (0 : Fin 2)) rfl (SSet.const V)
      rw [hr_snd, simplicialOvercategoryRestrict_projection]
      exact IsPullback.of_hasPullback (simplicialOvercategoryProjection (edgeOp f)) (SSet.const V)
    exact IsPullback.of_bot hbig (by rw [simplicialOvercategoryFiberRestrict_fst])
      (IsPullback.of_hasPullback (simplicialOvercategoryProjection (stdSimplex.δ (0 : Fin 2) ≫ edgeOp f)) (SSet.const V))
  have hpb_t : IsPullback
      (pullback.fst r₀ t ≫ pullback.fst (simplicialOvercategoryProjection (edgeOp f)) (SSet.const V))
      (pullback.snd r₀ t)
      (simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) rfl)
      (t ≫ pullback.fst (simplicialOvercategoryProjection (stdSimplex.δ (0 : Fin 2) ≫ edgeOp f)) (SSet.const V)) :=
    (IsPullback.of_hasPullback r₀ t).paste_horiz hpb_r₀
  have hpb_rm : IsPullback
      (pullback.fst r₀ t ≫ pullback.fst (simplicialOvercategoryProjection (edgeOp f)) (SSet.const V) ≫ e_src.inv)
      (pullback.snd r₀ t) (simplicialOvercategoryProjection k) (SSet.const d) :=
    hpb_t.of_iso (Iso.refl _) e_src.symm (Iso.refl _) e_tgt
      (by simp) (by simp) (by rw [← hsq]; simp) (by simp [hd_eq, t_D])
  let i_fib : pullback r₀ t ≅ rightMappingSpace d (overcategoryVertex s) := hpb_rm.isoPullback
  rw [← trivialKanFibrations_eq_rlp_monomorphisms]
  exact (trivialKanFibrations.arrow_mk_iso_iff
    (Arrow.isoMk i_fib (Iso.refl _) (terminal.hom_ext _ _))).2 (htriv_right d hd_π)

/-- **Sphere-cotensor locality criterion.** If an object `z ∈ presheaves A` satisfies the
homotopy-category extension property with respect to `sphereLiftArrow f n` for every `n : ℕ`,
then precomposition by `f` into `z` is an equivalence in `spaces`. -/
theorem isEquivalenceEdge_representedEdge_of_sphereLiftArrow_extensions {A : SSet.{u}}
    (f : (Δ[1] : SSet.{u + 1}) ⟶ presheaves A) (z : (presheaves A) _⦋0⦌)
    (hExt : ∀ (n : ℕ)
      (φ : HomotopyCategory.mk (edgeSource (sphereLiftArrow f n)) ⟶ HomotopyCategory.mk z),
      ∃ ψ : HomotopyCategory.mk (edgeTarget (sphereLiftArrow f n)) ⟶ HomotopyCategory.mk z,
        homMk (simplicialEdge (sphereLiftArrow f n)) ≫ ψ = φ) :
    IsEquivalenceEdge (LocalEquivalences.representedEdge z f) := by
  let X := presheaves A
  let C := X.op
  let : C.Quasicategory := quasicategory_op
  let V : C _⦋0⦌ := opObjEquiv.symm z
  let x := edgeSource f
  let y := edgeTarget f
  let s : Edge (opObjEquiv.symm y) (opObjEquiv.symm x) := opEdgeOf f
  let pOp : (Δ[0] : SSet.{u + 1}) ⟶ C := SSet.const (opObjEquiv.symm x)
  let D := simplicialOvercategory pOp
  let : D.Quasicategory := quasicategory_simplicialOvercategory pOp
  let π := simplicialOvercategoryProjection pOp
  have hπ : IsRightFibration π := isRightFibration_simplicialOvercategoryProjection pOp
  have hLiftOp : ∀ {a b : C _⦋0⦌} (e : Edge a b)
      (he : ∀ φ : HomotopyCategory.mk (edgeSource (unopEdge (SSet.yonedaEquiv.symm e.edge))) ⟶
          HomotopyCategory.mk z,
        ∃ ψ, homMk (simplicialEdge (unopEdge (SSet.yonedaEquiv.symm e.edge))) ≫ ψ = φ)
      (g : HomotopyCategory.mk V ⟶ HomotopyCategory.mk b),
      ∃ l : HomotopyCategory.mk V ⟶ HomotopyCategory.mk a, l ≫ homMk e = g := by
    intro a b e he g
    obtain ⟨ge, rfl⟩ := exists_edge_of_homotopyCategory_hom g
    let eX := unopEdge (SSet.yonedaEquiv.symm e.edge)
    let gX := unopEdge (SSet.yonedaEquiv.symm ge.edge)
    have hsrc_gX : edgeSource gX = opObjEquiv b := by
      have h := opEdge_tgt gX
      rw [edgeOp_unopEdge, Equiv.apply_symm_apply] at h
      exact opObjEquiv.symm.injective (h.symm.trans ge.tgt_eq)
    have htgt_gX : edgeTarget gX = z := by
      have h := opEdge_src gX
      rw [edgeOp_unopEdge, Equiv.apply_symm_apply] at h
      exact opObjEquiv.symm.injective (h.symm.trans ge.src_eq)
    have hsrc_eX : edgeSource eX = opObjEquiv b := by
      have h := opEdge_tgt eX
      rw [edgeOp_unopEdge, Equiv.apply_symm_apply] at h
      exact opObjEquiv.symm.injective (h.symm.trans e.tgt_eq)
    let gEdge : Edge (edgeSource eX) z :=
      (simplicialEdge gX).ofEq (hsrc_gX.trans hsrc_eX.symm) htgt_gX
    obtain ⟨ψ, hψ⟩ := he (homMk gEdge)
    obtain ⟨ψe, rfl⟩ := exists_edge_of_homotopyCategory_hom ψ
    obtain ⟨cs⟩ := compStruct_of_homMk_comp_eq hψ
    let τOp : (Δ[2] : SSet.{u + 1}) ⟶ C :=
      (stdSimplex.opIso ⦋2⦌).inv ≫ opFunctor.map (SSet.yonedaEquiv.symm cs.simplex)
    have hτOp_0 : stdSimplex.δ (0 : Fin 3) ≫ τOp = SSet.yonedaEquiv.symm e.edge := by
      dsimp only [τOp]
      rw [← Category.assoc, δ_comp_opIso_inv (0 : Fin 3), Category.assoc,
        ← opFunctor.map_comp, show (0 : Fin 3).rev = 2 from rfl]
      have h2 : stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm cs.simplex = eX := by
        apply SSet.yonedaEquiv.injective
        rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, cs.d₂]
        rfl
      rw [h2]
      exact edgeOp_unopEdge (SSet.yonedaEquiv.symm e.edge)
    have hτOp_1 : stdSimplex.δ (1 : Fin 3) ≫ τOp = SSet.yonedaEquiv.symm ge.edge := by
      dsimp only [τOp]
      rw [← Category.assoc, δ_comp_opIso_inv (1 : Fin 3), Category.assoc,
        ← opFunctor.map_comp, show (1 : Fin 3).rev = 1 from rfl]
      have h1 : stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm cs.simplex = gX := by
        apply SSet.yonedaEquiv.injective
        rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, cs.d₁]
        rfl
      rw [h1]
      exact edgeOp_unopEdge (SSet.yonedaEquiv.symm ge.edge)
    let le : Edge V a := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ τOp))
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, stdSimplex_δ_one_δ_two,
          Category.assoc, hτOp_1, ge.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
          SSet.yonedaEquiv_const]; rfl)
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, stdSimplex_δ_zero_δ_two,
          Category.assoc, hτOp_0, e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
          SSet.yonedaEquiv_const])
    refine ⟨homMk le, ?_⟩
    apply HomotopyCategory.homMk_comp_homMk
    exact
      { simplex := SSet.yonedaEquiv τOp
        d₂ := by
          change C.δ 2 (SSet.yonedaEquiv τOp) = _
          rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl
        d₀ := by
          change C.δ 0 (SSet.yonedaEquiv τOp) = _
          rw [← stdSimplex.yonedaEquiv_δ_comp, hτOp_0, Equiv.apply_symm_apply]; rfl
        d₁ := by
          change C.δ 1 (SSet.yonedaEquiv τOp) = _
          rw [← stdSimplex.yonedaEquiv_δ_comp, hτOp_1, Equiv.apply_symm_apply]; rfl }
  have hrlp_left (g : Edge V (opObjEquiv.symm x)) :
      (monomorphisms SSet.{u + 1}).rlp
        (terminal.from (leftMappingSpace (overcategoryVertex g) (overcategoryVertex s))) := by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    refine ⟨fun {φ φ'} _ ↦ ?_⟩
    suffices ∃ ψ : (Δ[n] : SSet.{u + 1}) ⟶
        leftMappingSpace (overcategoryVertex g) (overcategoryVertex s),
        (SSet.boundary n).ι ≫ ψ = φ by
      obtain ⟨ψ, hψ⟩ := this
      exact ⟨⟨ψ, hψ, terminal.hom_ext _ _⟩⟩
    cases n with
    | zero =>
      have hf_eq : unopEdge (SSet.yonedaEquiv.symm s.edge) = f := by
        change unopEdge (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (edgeOp f))) = f
        rw [Equiv.symm_apply_apply]
        exact unopEdge_edgeOp f
      have hExt0 : ∀ φ : HomotopyCategory.mk (edgeSource (unopEdge (SSet.yonedaEquiv.symm s.edge))) ⟶
          HomotopyCategory.mk z,
        ∃ ψ, homMk (simplicialEdge (unopEdge (SSet.yonedaEquiv.symm s.edge))) ≫ ψ = φ := by
        have h0 := hExt 0
        change ∀ φ : HomotopyCategory.mk (edgeSource f) ⟶ HomotopyCategory.mk z,
          ∃ ψ, homMk (simplicialEdge f) ≫ ψ = φ at h0
        revert h0
        generalize unopEdge (SSet.yonedaEquiv.symm s.edge) = u at hf_eq ⊢
        subst hf_eq
        exact id
      obtain ⟨l, hl⟩ := hLiftOp s hExt0 (homMk g)
      obtain ⟨l, rfl⟩ := exists_edge_of_homotopyCategory_hom l
      obtain ⟨e, -⟩ := exists_edge_overcategoryVertex hl
      have h₁ : simplicialJoinInl (Δ[0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫
          (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm e.edge =
            SSet.const (overcategoryVertex g) := by
        rw [← Category.assoc,
          show simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
            stdSimplex.δ (1 : Fin 2) from
            LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl,
          e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
      have h₂ : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫
          (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm e.edge =
            SSet.const (overcategoryVertex s) := by
        rw [← Category.assoc,
          show simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
            stdSimplex.δ (0 : Fin 2) from
            LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr,
          e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
      refine ⟨(leftMappingSpaceHomEquiv _ _ _).symm ⟨_, h₁, h₂⟩, ?_⟩
      ext
    | succ n =>
      let d := chooseSphereCotensorData f n
      let e := leftMappingSpaceHomEquiv (X := D) (∂Δ[n + 1] : SSet.{u + 1})
        (overcategoryVertex g) (overcategoryVertex s)
      obtain ⟨G, hG, hG'⟩ := d.hconst.exists_cone_extension hπ (SSet.boundary (n + 1)).ι d.hlim
        (e φ).val (e φ).property.2 (a := V) (by
          refine (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ π) (e φ).property.1).trans ((SSet.const_comp _ _).trans ?_))
          exact congrArg _ (simplicialOvercategoryProjection_overcategoryVertex g))
        (hLiftOp (d.hconst.apexEdge.map π) (hExt (n + 1)))
      refine ⟨(leftMappingSpaceHomEquiv (X := D) _ _ _).symm ⟨G, ?_, hG⟩, ?_⟩
      · refine Eq.trans ?_ (e φ).property.1
        refine Eq.trans ?_ (congrArg (simplicialJoinInl _ _ ≫ ·) hG')
        refine Eq.trans ?_ (Category.assoc _ _ _)
        exact congrArg (· ≫ G) ((Category.id_comp _).symm.trans
          (simplicialJoinInl_naturality (𝟙 (Δ[0] : SSet.{u + 1})) (SSet.boundary (n + 1)).ι).symm)
      · apply e.injective
        apply Subtype.ext
        refine (LeanFormalizations.Quasicategories.leftMappingSpaceHomEquiv_naturality _ _ _ _).trans ?_
        rw [Equiv.apply_symm_apply]
        exact hG'
  have htriv_right (d : D _⦋0⦌) (hd : π.app (op ⦋0⦌) d = V) :
      trivialKanFibrations (terminal.from (rightMappingSpace d (overcategoryVertex s))) := by
    let g : Edge V (opObjEquiv.symm x) := (overVertexEdgeStruct (opObjEquiv.symm x) d).ofEq hd rfl
    have hg : overcategoryVertex g = d := by
      have h1 := overcategoryVertex_overVertexEdgeStruct (opObjEquiv.symm x) d
      have h2 : g.edge = (overVertexEdgeStruct (opObjEquiv.symm x) d).edge := rfl
      rw [← h1]
      apply (simplicialOvercategoryVertexEquiv _).injective
      apply Subtype.ext
      rw [simplicialOvercategoryVertexEquiv_overcategoryVertex,
        simplicialOvercategoryVertexEquiv_overcategoryVertex, h2]
    have h := hrlp_left g
    rw [hg] at h
    obtain ⟨m, hm⟩ := exists_hasSimplicialHomotopyInverse_rightMappingSpace_leftMappingSpace d
      (overcategoryVertex s)
    have := rightMappingSpace_kanComplex d (overcategoryVertex s)
    have := LeanFormalizations.Quasicategories.leftMappingSpace_kanComplex d (overcategoryVertex s)
    rw [← trivialKanFibrations_eq_rlp_monomorphisms,
      ← simplicialGeometricWeakEquivalences_toPoint_iff_trivialKanFibrations] at h
    exact (simplicialGeometricWeakEquivalences_toPoint_iff_trivialKanFibrations _).1
      ((isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
        (simplicialGeometricWeakEquivalences_of_homotopyInverse hm)).2 h)
  have hcart := trivialKanFibrations_cartesianEdgeFiberSquareTop_of_sliceFibers f V htriv_right
  rw [← isIso_eHomWhiskerRight_iff_isEquivalenceEdge_representedEdge,
    ← map_edgePrecomp_eq_eHomWhiskerRight,
    isIso_map_edgePrecomp_iff_representableSectionRestriction,
    ← coneFiberRestriction_iff_representableSectionRestriction,
    hasSimplicialHomotopyInverse_under_iff_overOp]
  exact hasSimplicialHomotopyInverse_of_trivialKanFibrations hcart

/-! ### Section 3: Smallness of `h(presheaves A)` hom-sets -/

/-- Every hom-set in the homotopy category of `presheaves A` is `u`-small. -/
theorem small_hom_presheaves_homotopyCategory {A : SSet.{u}}
    (x y : (presheaves A) _⦋0⦌) :
    Small.{u} (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) := by
  obtain ⟨K, hK, _, g, hg⟩ := locallySmall_printedPresheaves A x y
  let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
  obtain ⟨g', -, hgg'⟩ := (hasSimplicialHomotopyInverse_iff_geometric g).2 hg
  let edgeOfVert (v : (rightMappingSpace x y) _⦋0⦌) : Edge x y :=
    let e : (Δ[1] : SSet.{u + 1}) ⟶ presheaves A :=
      (simplicialJoinStdIso 0 0).inv ≫
        (rightMappingSpaceHomEquiv (Δ[0] : SSet.{u + 1}) x y (SSet.const v)).val
    Edge.mk (SSet.yonedaEquiv e)
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp]
        dsimp only [e]
        rw [← Category.assoc, δ₁_comp_joinStdIso_0_0_inv,
          (rightMappingSpaceHomEquiv _ x y (SSet.const v)).property.1, SSet.yonedaEquiv_const])
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp]
        dsimp only [e]
        rw [← Category.assoc, δ₀_comp_joinStdIso_0_0_inv,
          (rightMappingSpaceHomEquiv _ x y (SSet.const v)).property.2, SSet.yonedaEquiv_const])
  have hsame (γ : (Δ[1] : SSet.{u + 1}) ⟶ rightMappingSpace x y) :
      homMk (edgeOfVert (edgeSource γ)) = homMk (edgeOfVert (edgeTarget γ)) := by
    let σ : (Δ[2] : SSet.{u + 1}) ⟶ presheaves A :=
      (simplicialJoinStdIso 1 0).inv ≫ (rightMappingSpaceHomEquiv (Δ[1] : SSet.{u + 1}) x y γ).val
    have h2 : stdSimplex.δ (2 : Fin 3) ≫ σ = SSet.const x := by
      dsimp only [σ]
      rw [← Category.assoc, δ₂_comp_joinStdIso_1_0_inv,
        (rightMappingSpaceHomEquiv _ x y γ).property.1]
    have h1 : stdSimplex.δ (1 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm (edgeOfVert (edgeSource γ)).edge := by
      dsimp only [σ, edgeOfVert]
      change stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv ≫ _ =
        SSet.yonedaEquiv.symm (SSet.yonedaEquiv _)
      rw [Equiv.symm_apply_apply, ← Category.assoc,
        show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl,
        δ_castSucc_comp_joinStdIso_1_0_inv, Category.assoc]
      congr 1
      have hn := rightMappingSpaceHomEquiv_naturality x y (stdSimplex.δ (1 : Fin 2)) γ
      rw [← hn, stdSimplex.δ_one_eq_const, SSet.const_comp]
    have h0 : stdSimplex.δ (0 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm (edgeOfVert (edgeTarget γ)).edge := by
      dsimp only [σ, edgeOfVert]
      change stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv ≫ _ =
        SSet.yonedaEquiv.symm (SSet.yonedaEquiv _)
      rw [Equiv.symm_apply_apply, ← Category.assoc,
        show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,
        δ_castSucc_comp_joinStdIso_1_0_inv, Category.assoc]
      congr 1
      have hn := rightMappingSpaceHomEquiv_naturality x y (stdSimplex.δ (0 : Fin 2)) γ
      rw [← hn, stdSimplex.δ_zero_eq_const, SSet.const_comp]
    have hcomp : homMk (Edge.id x) ≫ homMk (edgeOfVert (edgeTarget γ)) =
        homMk (edgeOfVert (edgeSource γ)) := by
      apply HomotopyCategory.homMk_comp_homMk
      exact
        { simplex := SSet.yonedaEquiv σ
          d₂ := by
            change (presheaves A).δ 2 (SSet.yonedaEquiv σ) = (presheaves A).σ 0 x
            rw [← stdSimplex.yonedaEquiv_δ_comp, h2]
            change ((SSet.const x : (Δ[1] : SSet.{u + 1}) ⟶ presheaves A).app (op ⦋1⦌))
              (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = (presheaves A).σ 0 x
            rw [SSet.const_app]
            exact congrArg (fun u : ⦋1⦌ ⟶ ⦋0⦌ ↦ (presheaves A).map u.op x) (Subsingleton.elim _ _)
          d₀ := by
            change (presheaves A).δ 0 (SSet.yonedaEquiv σ) = _
            rw [← stdSimplex.yonedaEquiv_δ_comp, h0, Equiv.apply_symm_apply]; rfl
          d₁ := by
            change (presheaves A).δ 1 (SSet.yonedaEquiv σ) = _
            rw [← stdSimplex.yonedaEquiv_δ_comp, h1, Equiv.apply_symm_apply]; rfl }
    rw [← hcomp, HomotopyCategory.homMk_id, Category.id_comp]
  let : Small.{u} (K _⦋0⦌) := hK (op ⦋0⦌)
  apply small_of_surjective (f := fun k : K _⦋0⦌ ↦ homMk (edgeOfVert (g.app (op ⦋0⦌) k)))
  intro φ
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom φ
  let a : { m : simplicialJoin (Δ[0] : SSet.{u + 1}) Δ[0] ⟶ presheaves A //
      simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] ≫ m = SSet.const x ∧
        simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] ≫ m = SSet.const y } :=
    ⟨(simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm e.edge,
      by
        rw [← Category.assoc,
          show simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
            stdSimplex.δ (1 : Fin 2) from
            LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl,
          e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]; rfl,
      by
        rw [← Category.assoc,
          show simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
            stdSimplex.δ (0 : Fin 2) from
            LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr,
          e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]; rfl⟩
  let v : (rightMappingSpace x y) _⦋0⦌ :=
    SSet.yonedaEquiv ((rightMappingSpaceHomEquiv (Δ[0] : SSet.{u + 1}) x y).symm a)
  have hv_edge : edgeOfVert v = e := by
    apply Edge.ext
    dsimp only [edgeOfVert]
    change SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      (rightMappingSpaceHomEquiv (Δ[0] : SSet.{u + 1}) x y (SSet.const v)).val) = e.edge
    have hc : SSet.const v = (rightMappingSpaceHomEquiv (Δ[0] : SSet.{u + 1}) x y).symm a := by
      rw [← SSet.yonedaEquiv_symm_zero]; exact Equiv.symm_apply_apply _ _
    rw [hc, Equiv.apply_symm_apply]
    dsimp only [a]
    rw [Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]
  obtain ⟨H⟩ := hgg'
  let γ : (Δ[1] : SSet.{u + 1}) ⟶ rightMappingSpace x y :=
    lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ H.h
  have hγ0 : edgeSource γ = g.app (op ⦋0⦌) (g'.app (op ⦋0⦌) v) := by
    have h1 : stdSimplex.δ (1 : Fin 2) ≫ γ = SSet.const (g.app (op ⦋0⦌) (g'.app (op ⦋0⦌) v)) := by
      dsimp only [γ]
      rw [← Category.assoc,
        show stdSimplex.δ (1 : Fin 2) ≫ lift (SSet.const v) (𝟙 _) =
          SSet.const v ≫ SSet.ι₀ from by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀, stdSimplex.δ_one_eq_const, SSet.comp_const],
        Category.assoc, H.h₀, SSet.const_comp]
      rfl
    rw [edgeSource_eq_yonedaEquiv_δ₁, h1, SSet.yonedaEquiv_const]
  have hγ1 : edgeTarget γ = v := by
    have h1 : stdSimplex.δ (0 : Fin 2) ≫ γ = SSet.const v := by
      dsimp only [γ]
      rw [← Category.assoc,
        show stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.const v) (𝟙 _) =
          SSet.const v ≫ SSet.ι₁ from by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁, stdSimplex.δ_zero_eq_const, SSet.comp_const],
        Category.assoc, H.h₁, Category.comp_id]
    rw [edgeTarget_eq_yonedaEquiv_δ₀, h1, SSet.yonedaEquiv_const]
  refine ⟨g'.app (op ⦋0⦌) v, ?_⟩
  change homMk (edgeOfVert (g.app (op ⦋0⦌) (g'.app (op ⦋0⦌) v))) = homMk e
  rw [← hγ0, hsame γ, hγ1, hv_edge]

/-! ### Section 4: HTT Proposition 5.5.4.15 for `presheaves A` -/

/-- **HTT Proposition 5.5.4.15 (1)** for `presheaves A`: for any `u`-small set `S` of morphisms
in `presheaves A`, every presheaf `x` admits a morphism `f : x ⟶ y` in
`stronglySaturatedClosure.{u + 1, u} S` with `y` `S`-local.

This is the specialization of the general presentable form
`IsPresentableQuasicategory.exists_edge_mem_stronglySaturatedClosure_isLocal` (HTT 5.5.4.15 (1))
along `isPresentableQuasicategory_printedPresheaves`. -/
theorem exists_local_in_stronglySaturatedClosure_presheaves {A : SSet.{u}}
    (S : Set ((Δ[1] : SSet.{u + 1}) ⟶ presheaves A)) [Small.{u} S]
    (x : (presheaves A) _⦋0⦌) :
    ∃ f : (Δ[1] : SSet.{u + 1}) ⟶ presheaves A,
      edgeSource f = x ∧ f ∈ stronglySaturatedClosure.{u + 1, u} S ∧
      LocalEquivalences.IsLocal S (edgeTarget f) := by
  obtain ⟨y, e, he, hy⟩ := (isPresentableQuasicategory_printedPresheaves A
    ).exists_edge_mem_stronglySaturatedClosure_isLocal.{u + 1, u} S x
  refine ⟨_, ?_, he, ?_⟩
  · rw [edgeSource_eq_yonedaEquiv_δ₁, e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
      SSet.yonedaEquiv_const]
  · rwa [edgeTarget_eq_yonedaEquiv_δ₀, e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
      SSet.yonedaEquiv_const]

/-- **HTT Proposition 5.5.4.15 (3)** for `presheaves A`: for any `u`-small set `S` of morphisms
in `presheaves A`, the full subcategory of `S`-local objects is reflective.

This is the specialization of the general presentable form
`IsPresentableQuasicategory.isReflectiveSubcategory_isLocal` (HTT 5.5.4.15 (3)) along
`isPresentableQuasicategory_printedPresheaves`. -/
theorem isReflectiveSubcategory_localObjects_presheaves {A : SSet.{u}}
    (S : Set ((Δ[1] : SSet.{u + 1}) ⟶ presheaves A)) [Small.{u} S] :
    IsReflectiveSubcategory (localObjectProperty S) :=
  (isPresentableQuasicategory_printedPresheaves A).isReflectiveSubcategory_isLocal.{u + 1, u} S

/-- **HTT Proposition 5.5.4.15 (4), (i) ⇔ (ii)** for `presheaves A`: for any `u`-small set `S` of
morphisms in `presheaves A`, the `S`-local equivalences coincide with `stronglySaturatedClosure.{u + 1, u} S`.

This is the specialization of the general presentable form
`IsPresentableQuasicategory.isLocalEquivalence_iff_mem_stronglySaturatedClosure`
(HTT 5.5.4.15 (4)) along `isPresentableQuasicategory_printedPresheaves`. -/
theorem isLocalEquivalence_iff_mem_stronglySaturatedClosure_presheaves {A : SSet.{u}}
    (S : Set ((Δ[1] : SSet.{u + 1}) ⟶ presheaves A)) [Small.{u} S]
    (f : (Δ[1] : SSet.{u + 1}) ⟶ presheaves A) :
    LocalEquivalences.IsLocalEquivalence S f ↔ f ∈ stronglySaturatedClosure.{u + 1, u} S :=
  (isPresentableQuasicategory_printedPresheaves A
    ).isLocalEquivalence_iff_mem_stronglySaturatedClosure.{u + 1, u} S f

/-- **HTT Proposition 5.5.4.15 (4), (ii) ⇔ (iii)** for `presheaves A`: any left adjoint
`L : presheaves A ⟶ fullSubcategory (presheaves A) (localObjectProperty S)` for a `u`-small set `S`
inverts precisely `stronglySaturatedClosure.{u + 1, u} S`. -/
theorem invertedArrows_eq_stronglySaturatedClosure_presheaves {A : SSet.{u}}
    (S : Set ((Δ[1] : SSet.{u + 1}) ⟶ presheaves A)) [Small.{u} S]
    {L : presheaves A ⟶ (fullSubcategory (presheaves A) (localObjectProperty S) : SSet.{u + 1})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory (presheaves A) (localObjectProperty S)).ι) :
    invertedArrows L = stronglySaturatedClosure.{u + 1, u} S := by
  ext f
  rw [mem_invertedArrows_localObjectProperty_iff S hL f,
    isLocalEquivalence_iff_mem_stronglySaturatedClosure_presheaves S f]

/-! ### Section 5: Specialization to `siteSheaves J` -/

/-- For any Grothendieck topology `J` on a small ∞-category `C`, `siteSheaves J` is a reflective
subcategory of `presheaves C`. -/
theorem isReflectiveSubcategory_siteSheaves {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) :
    IsReflectiveSubcategory (siteSheafProperty J) := by
  let : Small.{u} (coveringMonos J) := small_coveringMonos J
  exact isReflectiveSubcategory_localObjects_presheaves (coveringMonos J)

/-- For any Grothendieck topology `J` on `C`, the `coveringMonos J`-local equivalences coincide
with `stronglySaturatedClosure.{u + 1, u} (coveringMonos J)`. -/
theorem isLocalEquivalence_coveringMonos_iff_mem_stronglySaturatedClosure
    {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C)
    (f : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C) :
    LocalEquivalences.IsLocalEquivalence (coveringMonos J) f ↔
      f ∈ stronglySaturatedClosure.{u + 1, u} (coveringMonos J) := by
  let : Small.{u} (coveringMonos J) := small_coveringMonos J
  exact isLocalEquivalence_iff_mem_stronglySaturatedClosure_presheaves (coveringMonos J) f

/-- Any sheafification left adjoint `L : presheaves C ⟶ siteSheaves J` inverts precisely
`stronglySaturatedClosure.{u + 1, u} (coveringMonos J)`. -/
theorem invertedArrows_sheafification_eq_stronglySaturatedClosure
    {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C)
    {L : presheaves C ⟶ (siteSheaves J : SSet.{u + 1})}
    (hL : IsQuasicategoryLeftAdjoint L (siteSheaves J).ι) :
    invertedArrows L = stronglySaturatedClosure.{u + 1, u} (coveringMonos J) := by
  let : Small.{u} (coveringMonos J) := small_coveringMonos J
  exact invertedArrows_eq_stronglySaturatedClosure_presheaves (coveringMonos J) hL

end

end HigherToposTheory
