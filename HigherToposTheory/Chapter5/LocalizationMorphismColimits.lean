module

public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.StronglySaturatedEquivalences
import HigherToposTheory.Chapter4.SectionSpaceGluing
import HigherToposTheory.Chapter4.WeaklyContractibleRightAnodyneJoins
import HigherToposTheory.Chapter5.KappaCofinalUndercategories
import all HigherToposTheory.Chapter5.ContravariantColimitRestriction
import all HigherToposTheory.Chapter4.LimitSectionCriterion
import all HigherToposTheory.Chapter4.KappaSmallColimitStableSubcategory
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.FactorizationLocalization
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import all HigherToposTheory.Chapter5.StronglySaturatedSpaceTensor
import all HigherToposTheory.Chapter5.SiftedColimitProducts
import all HigherToposTheory.Chapter5.ProductPreservingPresheaves

/-!
# Objects which admit a localization morphism

Let `X` be an ∞-category with small colimits and let `P` be a property of its objects. HTT
Proposition 5.2.7.8 (April 9, 2017,
[PDF p. 385](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=385)) says that the full
subcategory on `P` is reflective exactly when every object `x` of `X` is the source of a
localization morphism, that is, of a morphism `x ⟶ y` with `y` in `P` such that
`Map(y, z) ⟶ Map(x, z)` is an equivalence for all `z` in `P`. This file studies the objects `x`
which have this property (`HasLocalizationMorphism`).

* `hasLocalizationMorphism_colimitConeApex_of_cone`: let `t` be a colimit cone and `s` another
  cone over the same diagram. If the objects of `P` see `s` as a colimit cone and the apex of `s`
  is the source of a localization morphism, so is the apex of `t`.
* `hasLocalizationMorphism_colimitConeApex`: if `P` is closed under the colimits of a small shape
  `K` in `X`, so is the class of sources of localization morphisms.

* `isColimitDiagram_fullSubcategory_ι`: the inclusion of the full subcategory on `P` preserves the
  colimits under which it is closed.
* `sectionSpaceRestriction_map_iff_of_leftAdjoint`: let `F` be left adjoint to `G` and let `s` be a
  cone over a diagram with a colimit. The maps from `s` to `G z` satisfy the limit condition
  exactly when the maps from `F s` to `z` do.

The first two reduce the construction of a reflection to a class of objects which generates `X`
under the colimits which `P` admits. No set of generating morphisms and no small object argument is
needed. The argument for the second statement: a diagram of sources of localization morphisms
lifts to a diagram of localization morphisms, by HTT Proposition 5.2.7.8 for the full subcategory
of these sources. Its colimit in the arrow category is a morphism which the objects of `P` see
as an equivalence, because these morphisms are strongly saturated (HTT Lemma 5.5.4.11).
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u w

namespace HigherToposTheory

noncomputable section

namespace LocalizationMorphismColimits

open LocalEquivalences ProductPreservingPresheaves

set_option backward.isDefEq.respectTransparency false

private abbrev W := simplicialGeometricWeakEquivalences.{u}

local notation "preHom" => eHomWhiskerRight SimplicialGeometricHomotopyCategory

variable {X : SSet.{u}} [X.Quasicategory] (P : ObjectProperty X.HomotopyCategory)

private theorem rightFibrations_overProjection (z : X _⦋0⦌) : rightFibrations (overProjection z) :=
  (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)

/-- The restriction of a diagram along `i` is not seen by maps into the objects of `P`. -/
private def IsLocalRestriction {A B : SSet.{u}} (i : A ⟶ B) (b : B ⟶ X) : Prop :=
  ∀ z : X _⦋0⦌, P (HomotopyCategory.mk z) → W (sectionSpaceRestriction i (overProjection z) b)

private theorem isIso_nativePrecomposition_iff (z : X _⦋0⦌) (f : (Δ[1] : SSet.{u}) ⟶ X) :
    IsIso (nativePrecomposition z f) ↔
      W (sectionSpaceRestriction (stdSimplex.δ (1 : Fin 2)) (overProjection z) f) := by
  refine (isIso_reverseEdgeTransport_iff_geometricRestriction _ _ f).trans ?_
  exact (geometric_sectionSpaceRestriction_iff_of_targetIso
    (simplicialOvercategoryIsoShared (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X))
    (simplicialOvercategoryIsoShared_projection _) f _).symm

/-- The edges of `X` that every object of `P` sees as equivalences. -/
private def localEdges : Set ((Δ[1] : SSet.{u}) ⟶ X) :=
  {f | ∀ z : X _⦋0⦌, P (HomotopyCategory.mk z) → IsIso (nativePrecomposition z f)}

private theorem isIso_preHom_iff (z : X _⦋0⦌) (f : (Δ[1] : SSet.{u}) ⟶ X) :
    IsIso (preHom (eEdge (edgeOfSimplicialMap f)) (eVertex X z)) ↔
      IsIso (nativePrecomposition z f) := by
  refine Iff.trans ?_ (isIso_nativePrecomposition_iff z f).symm
  refine Iff.trans ?_ (geometric_restrict_iff_of_right (rightFibrations_overProjection z) f _)
  refine Iff.trans ?_ (isIso_map_edgePrecomp_iff_representableSectionRestriction f z)
  refine Iff.of_eq (congrArg (fun g ↦ IsIso g) ?_)
  rw [eEdge, homotopyEnrichmentEdge_raw]
  exact (map_edgePrecomp_eq_eHomWhiskerRight f z).symm

/-- A localization morphism is a local edge with target in `P`. -/
private theorem isLocalizationMorphism_iff_localEdges (f : (Δ[1] : SSet.{u}) ⟶ X) :
    IsLocalizationMorphism P f ↔
      P (HomotopyCategory.mk (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) ∧
        f ∈ localEdges P := by
  rw [isLocalizationMorphism_iff]
  refine and_congr Iff.rfl (forall₂_congr fun z _ ↦ ?_)
  exact Iff.trans (Iff.of_eq (by rw [eEdge, homotopyEnrichmentEdge_raw])) (isIso_preHom_iff z f)

private theorem isStronglySaturated_localEdges (hX : PresheafAmbient.AdmitsSmallColimits.{w, u} X) :
    IsStronglySaturated.{u, w} (localEdges P) := by
  have h := isStronglySaturated_nativeLocalEquivalences.{u, w}
    (fun K hK p ↦ @hX K hK p) (localEdges P)
  convert h using 1
  exact Set.Subset.antisymm (fun f hf z hz ↦ hz f hf) (fun f hf z hz ↦ hf z fun g hg ↦ hg z hz)

/-! ## Restriction of sections along right anodyne maps -/

/-- The restriction maps between spaces of sections, for a composite of maps of diagrams. -/
private theorem geometric_restriction_comp_iff {E S A B D : SSet.{u}} (p : E ⟶ S) (i : A ⟶ B)
    (j : B ⟶ D) (b : D ⟶ S) :
    W (sectionSpaceRestriction (i ≫ j) p b) ↔
      W (sectionSpaceRestriction j p b ≫ sectionSpaceRestriction i p (j ≫ b)) := by
  have h := sectionSpaceRestrictTo_comp p j i (rfl : j ≫ b = j ≫ b) (rfl : i ≫ j ≫ b = i ≫ j ≫ b)
  rw [sectionSpaceRestrictTo_rfl, sectionSpaceRestrictTo_rfl] at h
  refine Iff.trans ?_ (Iff.of_eq (congrArg (fun g ↦ W g) h)).symm
  rw [sectionSpaceRestrictTo_eq]
  exact (W.cancel_right_of_respectsIso _ _).symm

private theorem geometric_restriction_of_isRightAnodyne {E S A B : SSet.{u}} {p : E ⟶ S}
    (hp : rightFibrations p) (b : B ⟶ S) {i : A ⟶ B} (hi : IsRightAnodyne i) :
    W (sectionSpaceRestriction i p b) := by
  have : Mono i := mono_of_isRightAnodyne hi
  apply simplicialGeometricWeakEquivalences_of_homotopyInverse
  apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
  rw [SSet.rlp_monomorphisms]
  exact trivialKanFibrations_sectionSpaceRestriction_of_contravariant p hp b i
    (contravariantHEquivalences_of_isRightAnodyne _ hi)

/-- Two cones over the same diagram, the first one a colimit cone, are joined by a diagram on
the join with an interval. -/
private theorem exists_joinInterval {K : SSet.{u}}
    (t s : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X) (ht : IsColimitDiagram t)
    (h : simplicialJoinInl K Δ[0] ≫ t = simplicialJoinInl K Δ[0] ≫ s) :
    ∃ T : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ X,
      simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ T = t ∧
      simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ T = s := by
  let d := simplicialJoinInl K Δ[0] ≫ t
  have : (simplicialUndercategory d).Quasicategory := quasicategory_simplicialUndercategory d
  let c' := (simplicialUndercategoryVertexEquiv d).symm ⟨s, h.symm⟩
  obtain ⟨e, he₁, he₀⟩ := LeanFormalizations.Quasicategories.IsInitial.exists_hom ht c'
  refine ⟨(simplicialUndercategoryHomEquiv d Δ[1] (SSet.yonedaEquiv.symm e)).val, ?_⟩
  have hface (i : Fin 2) (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X)
      (hf : simplicialJoinInl K Δ[0] ≫ f = d)
      (hi : (simplicialUndercategory d).δ i e =
        (simplicialUndercategoryVertexEquiv d).symm ⟨f, hf⟩) :
      simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ i) ≫
        (simplicialUndercategoryHomEquiv d Δ[1] (SSet.yonedaEquiv.symm e)).val = f := by
    rw [← simplicialUndercategoryHomEquiv_naturality]
    have : stdSimplex.δ i ≫ SSet.yonedaEquiv.symm e =
        SSet.yonedaEquiv.symm ((simplicialUndercategory d).δ i e) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    rw [this, hi, simplicialUndercategoryVertexEquiv_symm_apply, Equiv.symm_apply_apply,
      Equiv.apply_symm_apply]
  exact ⟨hface 1 t rfl he₁, hface 0 s h.symm he₀⟩

/-- Let `T` be a diagram on the join of `K` with an interval, seen as a map of cones, and let `z`
be an object which sees the first cone as a colimit cone. Then `z` sees the second cone as a
colimit cone exactly when it sees the map between the apexes as an equivalence. -/
private theorem joinInterval_test_iff {K : SSet.{u}} (T : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ X)
    (z : X _⦋0⦌) (h₁ : W (sectionSpaceRestriction (simplicialJoinInl K Δ[0]) (overProjection z)
      (simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ T))) :
    W (sectionSpaceRestriction (simplicialJoinInl K Δ[0]) (overProjection z)
      (simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ T)) ↔
        IsIso (nativePrecomposition z (simplicialJoinInr K Δ[1] ≫ T)) := by
  have hp := rightFibrations_overProjection z
  let E := overProjection z
  let j (i : Fin 2) : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ simplicialJoin K Δ[1] :=
    simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ i)
  have hn (i : Fin 2) : simplicialJoinInr K Δ[0] ≫ j i =
      stdSimplex.δ i ≫ simplicialJoinInr K (Δ[1] : SSet.{u}) := simplicialJoinInr_naturality _ _
  have hl (i : Fin 2) : simplicialJoinInl K Δ[0] ≫ j i = simplicialJoinInl K (Δ[1] : SSet.{u}) :=
    (simplicialJoinInl_naturality _ _).trans (Category.id_comp _)
  have hr (n : ℕ) (b : simplicialJoin K (Δ[n] : SSet.{u}) ⟶ X) :
      W (sectionSpaceRestriction (simplicialJoinInr K Δ[n]) E b) :=
    geometric_restriction_of_isRightAnodyne hp _
      (isRightAnodyne_simplicialJoinInr_of_isWeaklyContractible (isWeaklyContractible_stdSimplex _))
  have hj₀ : W (sectionSpaceRestriction (j 0) E T) :=
    geometric_restriction_of_isRightAnodyne hp _ (isRightAnodyne_simplicialJoin_map_id
      ((isRightAnodyne_iff_rightAnodyneExtensions _).2 rightAnodyneExtensions_terminalEndpoint))
  rw [isIso_nativePrecomposition_iff]
  calc
    _ ↔ W (sectionSpaceRestriction (simplicialJoinInl K Δ[0] ≫ j 0) E T) :=
      (W.precomp_iff _ _ hj₀).symm.trans (geometric_restriction_comp_iff _ _ _ _).symm
    _ ↔ W (sectionSpaceRestriction (simplicialJoinInl K Δ[0] ≫ j 1) E T) :=
      Iff.of_eq (congrArg (fun k ↦ W (sectionSpaceRestriction k E T)) ((hl 0).trans (hl 1).symm))
    _ ↔ W (sectionSpaceRestriction (j 1) E T) :=
      (geometric_restriction_comp_iff _ _ _ _).trans (W.postcomp_iff _ _ h₁)
    _ ↔ W (sectionSpaceRestriction (simplicialJoinInr K Δ[0] ≫ j 1) E T) :=
      (W.postcomp_iff _ _ (hr 0 _)).symm.trans (geometric_restriction_comp_iff _ _ _ _).symm
    _ ↔ W (sectionSpaceRestriction (stdSimplex.δ (1 : Fin 2) ≫
        simplicialJoinInr K (Δ[1] : SSet.{u})) E T) :=
      Iff.of_eq (congrArg (fun k ↦ W (sectionSpaceRestriction k E T)) (hn 1))
    _ ↔ _ := (geometric_restriction_comp_iff _ _ _ _).trans (W.precomp_iff _ _ (hr 1 T))

private theorem isColimitDiagram_iff_test {K : SSet.{u}}
    (t : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X) : IsColimitDiagram t ↔ ∀ z : X _⦋0⦌,
      W (sectionSpaceRestriction (simplicialJoinInl K Δ[0]) (overProjection z) t) :=
  (isColimitDiagram_iff_representableSectionRestriction t).trans
    (forall_congr' fun z ↦ geometric_restrict_iff_of_right (rightFibrations_overProjection z) _ _)

/-- The apex of a colimit cone maps to the apex of any cone over the same diagram which the
objects of `P` see as a colimit cone; this map is local. -/
private theorem exists_localEdge_of_isColimitDiagram {K : SSet.{u}}
    (t s : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X) (ht : IsColimitDiagram t)
    (h : simplicialJoinInl K Δ[0] ≫ t = simplicialJoinInl K Δ[0] ≫ s)
    (hs : IsLocalRestriction P (simplicialJoinInl K Δ[0]) s) :
    ∃ f : (Δ[1] : SSet.{u}) ⟶ X, f ∈ localEdges P ∧
      stdSimplex.δ (1 : Fin 2) ≫ f = simplicialJoinInr K Δ[0] ≫ t ∧
      stdSimplex.δ (0 : Fin 2) ≫ f = simplicialJoinInr K Δ[0] ≫ s := by
  obtain ⟨T, rfl, rfl⟩ := exists_joinInterval t s ht h
  have hn (i : Fin 2) : simplicialJoinInr K Δ[0] ≫
      simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ i) =
        stdSimplex.δ i ≫ simplicialJoinInr K (Δ[1] : SSet.{u}) :=
    simplicialJoinInr_naturality _ _
  refine ⟨simplicialJoinInr K Δ[1] ≫ T, fun z hz ↦ ?_, ?_, ?_⟩
  · exact (joinInterval_test_iff T z ((isColimitDiagram_iff_test _).1 ht z)).1 (hs z hz)
  · rw [← Category.assoc, ← hn, Category.assoc]
  · rw [← Category.assoc, ← hn, Category.assoc]

/-! ## Objects which admit a localization morphism -/

/-- The object `x` is the source of a localization morphism for the objects of `P`. -/
@[expose] def HasLocalizationMorphism (x : X _⦋0⦌) : Prop :=
  ∃ f : (Δ[1] : SSet.{u}) ⟶ X, f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x ∧
    IsLocalizationMorphism P f

variable {P} {K : SSet.{u}}

/-- A local edge into the source of a localization morphism composes to a localization morphism. -/
private theorem HasLocalizationMorphism.of_localEdge
    (hX : PresheafAmbient.AdmitsSmallColimits.{w, u} X) {f : (Δ[1] : SSet.{u}) ⟶ X}
    (hf : f ∈ localEdges P)
    (h : HasLocalizationMorphism P (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :
    HasLocalizationMorphism P (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
  obtain ⟨g, hg₀, hg⟩ := h
  obtain ⟨hgP, hgL⟩ := (isLocalizationMorphism_iff_localEdges P g).1 hg
  let e := edgeOfSimplicialMap f
  let d : Edge (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
      (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) :=
    Edge.mk (edgeOfSimplicialMap g).edge ((edgeOfSimplicialMap g).src_eq.trans hg₀)
      (edgeOfSimplicialMap g).tgt_eq
  obtain ⟨⟨p, hp⟩⟩ := Truncated.Quasicategory₂.fill21 e.toTruncated d.toTruncated
  let k := Edge.ofTruncated p
  let t : Edge.CompStruct e d k := Edge.CompStruct.ofTruncated hp
  let s : (Δ[2] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm t.simplex
  have h₂ : stdSimplex.δ 2 ≫ s = f := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, t.d₂]
    rfl
  have h₀ : stdSimplex.δ 0 ≫ s = g := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, t.d₀]
    rfl
  have h₁ : stdSimplex.δ 1 ≫ s = SSet.yonedaEquiv.symm k.edge := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, t.d₁, Equiv.apply_symm_apply]
  have hkL : SSet.yonedaEquiv.symm k.edge ∈ localEdges P := by
    rw [← h₁]
    exact ((isStronglySaturated_localEdges P hX).twoOfThree s).1 (h₂ ▸ hf) (h₀ ▸ hgL)
  have hk₀ := congrArg SSet.yonedaEquiv
    (stdSimplex.δ_comp_yonedaEquiv_symm k.edge (1 : Fin 2))
  have hk₁ := congrArg SSet.yonedaEquiv
    (stdSimplex.δ_comp_yonedaEquiv_symm k.edge (0 : Fin 2))
  have key (m : (Δ[1] : SSet.{u}) ⟶ X) (i j : Fin 2) (hij : i ≠ j) :
      m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) = SSet.yonedaEquiv (stdSimplex.δ j ≫ m) := by
    rw [SSet.yonedaEquiv_comp]
    congr 1
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact stdSimplex.obj₀Equiv.injective rfl
  refine ⟨SSet.yonedaEquiv.symm k.edge, ?_, (isLocalizationMorphism_iff_localEdges P _).2
    ⟨?_, hkL⟩⟩
  · rw [key _ 0 1 (by decide), hk₀, Equiv.apply_symm_apply]
    exact k.src_eq
  · rw [key _ 1 0 (by decide), hk₁, Equiv.apply_symm_apply]
    exact k.tgt_eq.symm ▸ hgP

/-! ## The reflection on the objects which admit a localization morphism -/

/-- A fully faithful functor reflects localization morphisms, and it preserves them when it hits
all the local objects. -/
private theorem isLocalizationMorphism_map_iff {Y : SSet.{u}} [Y.Quasicategory] {k : Y ⟶ X}
    (hk : SimplicialMap.IsFullyFaithful k)
    (hP : ∀ z : X _⦋0⦌, P (HomotopyCategory.mk z) → ∃ y : Y _⦋0⦌, k.app (op ⦋0⦌) y = z)
    {a b : Y _⦋0⦌} (e : Edge a b) :
    IsLocalizationMorphism P (SSet.yonedaEquiv.symm (e.map k).edge) ↔
      IsLocalizationMorphism (P.inverseImage (SSet.mapHomotopyCategory k))
        (SSet.yonedaEquiv.symm e.edge) := by
  have h (y : Y _⦋0⦌) : IsIso (preHom (eEdge e) (eVertex Y y)) ↔
      IsIso (preHom (eEdge (e.map k)) (eVertex X (k.app (op ⦋0⦌) y))) := by
    have := isIso_hMap_of_fullyFaithful k hk a y
    have := isIso_hMap_of_fullyFaithful k hk b y
    rw [← isIso_comp_right_iff _ (homotopyHomMap k (x := a) (y := y) rfl rfl), preHom_map,
      isIso_comp_left_iff]
  rw [isLocalizationMorphism_iff_isIso_precompose_edge,
    isLocalizationMorphism_iff_isIso_precompose_edge]
  refine and_congr Iff.rfl ⟨fun H y hy ↦ (h y).2 (H _ hy), fun H z hz ↦ ?_⟩
  obtain ⟨y, rfl⟩ := hP z hz
  exact (h y).1 (H y hz)

omit [X.Quasicategory] in
private theorem edgeOfArrowVertex_endpoint (v : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌)
    (i : (Δ[1] : SSet.{u}) _⦋0⦌) :
    (edgeOfArrowVertex v).app (op ⦋0⦌) i = (evalAtVertex i X).app (op ⦋0⦌) v := by
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, comp_evalAtVertex,
    edgeOfArrowVertex, ← Category.assoc, SSet.yonedaEquiv_symm_zero i]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, lift_fst, Category.comp_id]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- An object of `P` is its own localization. -/
theorem hasLocalizationMorphism_of_mem (hX : PresheafAmbient.AdmitsSmallColimits.{w, u} X)
    {z : X _⦋0⦌} (hz : P (HomotopyCategory.mk z)) : HasLocalizationMorphism P z := by
  have hc (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
      (SSet.const z : (Δ[1] : SSet.{u}) ⟶ X).app (op ⦋0⦌) v = z := by simp
  refine ⟨SSet.const z, hc _, (isLocalizationMorphism_iff_localEdges P _).2
    ⟨(hc _).symm ▸ hz, ?_⟩⟩
  exact (isStronglySaturated_localEdges P hX).mem_of_isEquivalenceEdge
    (hasInitialObject_of_admitsSmallColimits hX) (isEquivalenceEdge_const _)

/-- The full subcategory on the objects which admit a localization morphism. -/
private abbrev localizableObjects : ObjectProperty X.HomotopyCategory :=
  fun x ↦ HasLocalizationMorphism P (HomotopyCategory.objEquiv x)

/-- A diagram of objects which admit localization morphisms lifts to a diagram of localization
morphisms. -/
private theorem exists_localizationDiagram (hX : PresheafAmbient.AdmitsSmallColimits.{w, u} X)
    {K : SSet.{u}} (d : K ⟶ X) (h : ∀ k, HasLocalizationMorphism P (d.app (op ⦋0⦌) k)) :
    ∃ e : K ⟶ (ihom (Δ[1] : SSet.{u})).obj X,
      e ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) X = d ∧
      ∀ k, IsLocalizationMorphism P (edgeOfArrowVertex (e.app (op ⦋0⦌) k)) := by
  let R : ObjectProperty X.HomotopyCategory := localizableObjects (P := P)
  let Y : SSet.{u} := fullSubcategory X R
  let j : Y ⟶ X := (fullSubcategory X R).ι
  have hj : SimplicialMap.IsFullyFaithful j := isFullyFaithful_fullSubcategory_ι R
  let P' : ObjectProperty Y.HomotopyCategory := P.inverseImage (SSet.mapHomotopyCategory j)
  have hmem {x : X _⦋0⦌} (hx : HasLocalizationMorphism P x) : ∃ y : Y _⦋0⦌, j.app (op ⦋0⦌) y = x :=
    ⟨⟨x, (mem_fullSubcategory_obj_zero R x).2 hx⟩, rfl⟩
  have hPR {z : X _⦋0⦌} (hz : P (HomotopyCategory.mk z)) : HasLocalizationMorphism P z :=
    hasLocalizationMorphism_of_mem hX hz
  have hRefl : IsReflectiveSubcategory P' := by
    refine isReflectiveSubcategory_of_forall_exists_isLocalizationMorphism P' fun y ↦ ?_
    obtain ⟨f, hf₀, hf⟩ : HasLocalizationMorphism P (j.app (op ⦋0⦌) y) :=
      (mem_fullSubcategory_obj_zero R _).1 y.2
    have hfP := ((isLocalizationMorphism_iff_localEdges P f).1 hf).1
    have hrange : Subcomplex.range f ≤ fullSubcategory X R := by
      refine range_le_fullSubcategory_of_vertices R f fun v ↦ ?_
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      fin_cases i
      · exact ⟨f, rfl, hf⟩
      · exact hPR hfP
    let f' : (Δ[1] : SSet.{u}) ⟶ Y := Subcomplex.lift f hrange
    have hf' : f' ≫ j = f := Subcomplex.lift_ι _ _
    refine ⟨f', Subtype.ext hf₀, ?_⟩
    have H := isLocalizationMorphism_map_iff hj (fun z hz ↦ hmem (hPR hz))
      (edgeOfSimplicialMap f')
    have h₁ : SSet.yonedaEquiv.symm (edgeOfSimplicialMap f').edge = f' :=
      Equiv.symm_apply_apply _ _
    have h₂ : SSet.yonedaEquiv.symm ((edgeOfSimplicialMap f').map j).edge = f := by
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, h₁, hf']
    rw [h₁, h₂] at H
    exact H.1 hf
  obtain ⟨L, hL⟩ := hRefl
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hL
  have hcomp (y : Y _⦋0⦌) :
      IsLocalizationMorphism P (SSet.yonedaEquiv.symm ((η.component y).map j).edge) := by
    refine (isLocalizationMorphism_map_iff hj (fun z hz ↦ hmem (hPR hz)) _).2 ?_
    refine (isLocalizationMorphism_iff_isIso_precompose_edge P' _).2 ⟨?_, fun z hz ↦ ?_⟩
    · exact (mem_fullSubcategory_obj_zero P' _).1 (L.app (op ⦋0⦌) y).2
    · exact (unit_iff_isIso_preHom (isFullyFaithful_fullSubcategory_ι P') η).1 hη y
        ⟨z, (mem_fullSubcategory_obj_zero P' z).2 hz⟩
  let d' : K ⟶ Y := Subcomplex.lift d (range_le_fullSubcategory_of_vertices R d h)
  have hd' : d' ≫ j = d := Subcomplex.lift_ι _ _
  let G : K ⊗ (Δ[1] : SSet.{u}) ⟶ X := d' ▷ Δ[1] ≫ η.h ≫ j
  refine ⟨curry ((β_ (Δ[1] : SSet.{u}) K).hom ≫ G), ?_, fun k ↦ ?_⟩
  · rw [comp_evalAtVertex, uncurry_curry]
    have h₀ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫
        (β_ (Δ[1] : SSet.{u}) K).hom ≫ d' ▷ Δ[1] = d' ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [show lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫
      (β_ (Δ[1] : SSet.{u}) K).hom ≫ G = (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫
        (β_ (Δ[1] : SSet.{u}) K).hom ≫ d' ▷ Δ[1]) ≫ η.h ≫ j by
          simp only [G, Category.assoc], h₀, Category.assoc, reassoc_of% η.h₀]
    exact (congrArg (d' ≫ ·) (Category.id_comp j)).trans hd'
  · have hc := hcomp (d'.app (op ⦋0⦌) k)
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, η.component_yoneda] at hc
    convert hc using 1
    rw [edgeOfArrowVertex, ← SSet.yonedaEquiv_symm_comp, uncurry_natural_left, uncurry_curry,
      SSet.yonedaEquiv_symm_zero]
    simp only [G, ← Category.assoc]
    congr 2
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [IntervalCorrespondence.intervalEdge, SSet.comp_const, SSet.const_comp]

private theorem isLocalRestriction_of_isColimitDiagram {K : SSet.{u}}
    {t : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X} (ht : IsColimitDiagram t) :
    IsLocalRestriction P (simplicialJoinInl K Δ[0]) t := fun z _ ↦
  (isColimitDiagram_iff_test t).1 ht z

omit [X.Quasicategory] in
private theorem edge_source_eq {f : (Δ[1] : SSet.{u}) ⟶ X} {t : simplicialRightCone K ⟶ X}
    (h : stdSimplex.δ (1 : Fin 2) ≫ f = simplicialJoinInr K Δ[0] ≫ t) :
    f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = colimitConeApex t := by
  refine Eq.trans ?_ (congrArg SSet.yonedaEquiv h)
  rw [SSet.yonedaEquiv_comp]
  exact congrArg _ (stdSimplex.obj₀Equiv.injective rfl)

omit [X.Quasicategory] in
private theorem edge_target_eq {f : (Δ[1] : SSet.{u}) ⟶ X} {t : simplicialRightCone K ⟶ X}
    (h : stdSimplex.δ (0 : Fin 2) ≫ f = simplicialJoinInr K Δ[0] ≫ t) :
    f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = colimitConeApex t := by
  refine Eq.trans ?_ (congrArg SSet.yonedaEquiv h)
  rw [SSet.yonedaEquiv_comp]
  exact congrArg _ (stdSimplex.obj₀Equiv.injective rfl)

/-- Let `t` be a colimit cone and `s` a cone over the same diagram such that, for all `z` in `P`,
maps into `z` out of `s` agree with maps into `z` out of its diagram. A localization morphism out
of the apex of `s` gives one out of the
apex of `t`. -/
theorem hasLocalizationMorphism_colimitConeApex_of_cone
    (hX : PresheafAmbient.AdmitsSmallColimits.{w, u} X) {t s : simplicialRightCone K ⟶ X}
    (ht : IsColimitDiagram t)
    (h : simplicialRightConeDiagram.app K ≫ t = simplicialRightConeDiagram.app K ≫ s)
    (hs : ∀ z : X _⦋0⦌, P (HomotopyCategory.mk z) → simplicialGeometricWeakEquivalences
      (sectionSpaceRestriction (simplicialJoinInl K Δ[0])
        (simplicialOvercategoryProjection (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)) s))
    (H : HasLocalizationMorphism P (colimitConeApex s)) :
    HasLocalizationMorphism P (colimitConeApex t) := by
  obtain ⟨f, hf, h₁, h₀⟩ := exists_localEdge_of_isColimitDiagram P t s ht h hs
  exact edge_source_eq h₁ ▸ HasLocalizationMorphism.of_localEdge hX hf
    ((edge_target_eq h₀).symm ▸ H)

/-- The objects which admit a localization morphism are closed under the colimits under which `P`
is closed. -/
theorem hasLocalizationMorphism_colimitConeApex
    (hX : PresheafAmbient.AdmitsSmallColimits.{w, u} X) [FunctorToTypes.Small.{w} K]
    (hP : ∀ q : simplicialRightCone K ⟶ X, IsColimitDiagram q →
      (∀ k, P (HomotopyCategory.mk ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k))) →
        P (HomotopyCategory.mk (colimitConeApex q)))
    {q : simplicialRightCone K ⟶ X} (hq : IsColimitDiagram q)
    (h : ∀ k, HasLocalizationMorphism P ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k)) :
    HasLocalizationMorphism P (colimitConeApex q) := by
  obtain ⟨e, he, hloc⟩ := exists_localizationDiagram hX _ h
  obtain ⟨c, hc, hcolim⟩ := exists_colimitDiagram_functorSimplicialSet e
    fun s ↦ hX (K := K) (e ≫ evalAtVertex s X)
  have hev (i : (Δ[1] : SSet.{u}) _⦋0⦌) : IsColimitDiagram (c ≫ evalAtVertex i X) :=
    (isColimitDiagram_functorSimplicialSet_iff c fun s ↦
      hX (K := K) ((simplicialRightConeDiagram.app K ≫ c) ≫ evalAtVertex s X)).1 hcolim i
  have hbase (i : (Δ[1] : SSet.{u}) _⦋0⦌) (k : K _⦋0⦌) :
      (simplicialRightConeDiagram.app K ≫ c ≫ evalAtVertex i X).app (op ⦋0⦌) k =
        (edgeOfArrowVertex (e.app (op ⦋0⦌) k)).app (op ⦋0⦌) i := by
    rw [edgeOfArrowVertex_endpoint, reassoc_of% hc]
    rfl
  have hapex (i : (Δ[1] : SSet.{u}) _⦋0⦌) : colimitConeApex (c ≫ evalAtVertex i X) =
      (edgeOfArrowVertex (colimitConeApex c)).app (op ⦋0⦌) i := by
    rw [edgeOfArrowVertex_endpoint]
    exact SSet.yonedaEquiv_comp _ _
  refine hasLocalizationMorphism_colimitConeApex_of_cone hX (K := K) hq
    (s := c ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) X)
    (by rw [reassoc_of% hc, he]) (isLocalRestriction_of_isColimitDiagram (hev _)) ?_
  refine ⟨_, (hapex _).symm, (isLocalizationMorphism_iff_localEdges P _).2 ⟨?_, ?_⟩⟩
  · rw [← hapex]
    refine hP _ (hev _) fun k ↦ ?_
    rw [hbase]
    exact ((isLocalizationMorphism_iff_localEdges P _).1 (hloc k)).1
  · refine (isStronglySaturated_localEdges P hX).colimit ‹FunctorToTypes.Small.{w} K› hcolim
      fun k ↦ ?_
    rw [hc]
    exact ((isLocalizationMorphism_iff_localEdges P _).1 (hloc k)).2

/-- If the full subcategory on `P` is closed under the colimits of shape `K` in `X`, and the
diagram of a colimit cone in this subcategory has a colimit in `X`, then the inclusion preserves
this colimit cone. -/
theorem isColimitDiagram_fullSubcategory_ι
    (hP : ∀ q : simplicialRightCone K ⟶ X, IsColimitDiagram q →
      (∀ k, P (HomotopyCategory.mk ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k))) →
        P (HomotopyCategory.mk (colimitConeApex q)))
    {q : simplicialRightCone K ⟶ (fullSubcategory X P : SSet.{u})} (hq : IsColimitDiagram q)
    (h : ∃ t : simplicialRightCone K ⟶ X, simplicialRightConeDiagram.app K ≫ t =
      simplicialRightConeDiagram.app K ≫ q ≫ (fullSubcategory X P).ι ∧ IsColimitDiagram t) :
    IsColimitDiagram (q ≫ (fullSubcategory X P).ι) := by
  let i := (fullSubcategory X P).ι
  let p := simplicialRightConeDiagram.app K ≫ q
  obtain ⟨t, ht, htc⟩ := h
  let c := (simplicialUndercategoryVertexEquiv (p ≫ i)).symm
    ⟨t, ht.trans (Category.assoc _ _ _).symm⟩
  have hct : (simplicialUndercategoryVertexEquiv (p ≫ i) c).val = t :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hc : IsInfinityColimit (p ≫ i) c := by
    rw [isInfinityColimit_iff_isColimitDiagram, hct]
    exact htc
  have hcP : P (HomotopyCategory.mk
      ((simplicialUndercategoryProjection (p ≫ i)).app (op ⦋0⦌) c)) := by
    refine (congrArg (fun x ↦ P (HomotopyCategory.mk x))
      ((congrArg rightConePoint hct).symm.trans (vertex_apex _ c))).mp (hP t htc fun k ↦ ?_)
    rw [ht]
    exact (mem_fullSubcategory_obj_zero P _).1 (p.app (op ⦋0⦌) k).2
  obtain ⟨d, hd, hdc⟩ := exists_isInfinityColimit_of_fullSubcategory P p c hc hcP
  let e := (simplicialUndercategoryVertexEquiv p).symm ⟨q, rfl⟩
  have he : IsInfinityColimit p e := hq
  obtain ⟨iso⟩ := colimit_iso p hdc he
  have hM : IsInfinityColimit (p ≫ i)
      ((simplicialUndercategoryPostcomp p i).app (op ⦋0⦌) d) := hd.symm ▸ hc
  have hE := colimit_of_iso (p ≫ i) ((SSet.mapHomotopyCategory
    (simplicialUndercategoryPostcomp p i)).mapIso iso) hM
  change IsInfinityColimit (p ≫ i) ((simplicialUndercategoryPostcomp p i).app (op ⦋0⦌) e) at hE
  rw [isInfinityColimit_iff_isColimitDiagram, simplicialUndercategoryVertexEquiv_postcomp,
    Equiv.apply_symm_apply] at hE
  exact hE

/-! ## Adjoint functors -/

section Adjunction

variable {Y : SSet.{u}} [Y.Quasicategory] {F : X ⟶ Y} {G : Y ⟶ X}

omit [X.Quasicategory] [Y.Quasicategory] in
/-- The unit of an adjunction is natural in the enriched homotopy category. -/
private theorem eEdge_comp_unit (η : AdjunctionUnitTransformation F G) {a b : X _⦋0⦌}
    (e : Edge a b) : eEdge e ≫ eEdge (η.component b) =
      eEdge (η.component a) ≫ eEdge ((e.map F).map G) := by
  apply (eHomEquiv SimplicialGeometricHomotopyCategory).injective
  rw [← LeanFormalizations.Quasicategories.EnrichedEquivalence.postcomp,
    ← LeanFormalizations.Quasicategories.EnrichedEquivalence.precomp]
  change homotopyEnrichmentEdge e ≫ _ = homotopyEnrichmentEdge (e.map (F ≫ G)) ≫ _
  rw [← homotopyEnrichmentEdge_map, Category.assoc]
  exact congrArg _ (preHom_naturality (L := F ≫ G) η a b)

/-- For a left adjoint `F` of `G`, the object `G z` sees an edge as an equivalence exactly when `z`
sees its image under `F` as an equivalence. -/
private theorem isIso_nativePrecomposition_map_iff (hF : IsQuasicategoryLeftAdjoint F G)
    (z : Y _⦋0⦌) (f : (Δ[1] : SSet.{u}) ⟶ X) :
    IsIso (nativePrecomposition (G.app (op ⦋0⦌) z) f) ↔ IsIso (nativePrecomposition z (f ≫ F)) := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hF
  rw [← isIso_preHom_iff, ← isIso_preHom_iff]
  let e := edgeOfSimplicialMap f
  let Gz := eVertex X (G.app (op ⦋0⦌) z)
  change IsIso (preHom (eEdge e) Gz) ↔ IsIso (preHom (eEdge (e.map F)) (eVertex Y z))
  have hu := η.isUnit_iff_isIso_geometricHomMap.1 hη
  have ha := hu (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) z
  have hb := hu (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) z
  have h : η.geometricHomMap _ z ≫ preHom (eEdge e) Gz =
      preHom (eEdge (e.map F)) (eVertex Y z) ≫ η.geometricHomMap _ z := by
    have hw := congrArg (fun k ↦ preHom k Gz) (eEdge_comp_unit η e)
    rw [eHomWhiskerRight_comp, eHomWhiskerRight_comp] at hw
    have hm := preHom_map G (e.map F) z
    rw [η.geometricHomMap_eq, η.geometricHomMap_eq, Category.assoc]
    exact (congrArg (homotopyHomMap G rfl rfl ≫ ·) hw).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hm.symm).trans (Category.assoc _ _ _)))
  rw [← isIso_comp_left_iff (η.geometricHomMap _ z), h, isIso_comp_right_iff]

/-- Let `F` be left adjoint to `G`, let `t` be a colimit cone and `s` a cone over the same diagram.
An object `G z` sees `s` as a colimit cone exactly when `z` sees the image of `s` under `F` as a
colimit cone. -/
theorem sectionSpaceRestriction_map_iff_of_leftAdjoint (hF : IsQuasicategoryLeftAdjoint F G)
    {t s : simplicialRightCone K ⟶ X} (ht : IsColimitDiagram t)
    (h : simplicialRightConeDiagram.app K ≫ t = simplicialRightConeDiagram.app K ≫ s)
    (z : Y _⦋0⦌) :
    simplicialGeometricWeakEquivalences (sectionSpaceRestriction (simplicialJoinInl K Δ[0])
        (simplicialOvercategoryProjection
          (SSet.const (G.app (op ⦋0⦌) z) : (Δ[0] : SSet.{u}) ⟶ X)) s) ↔
      simplicialGeometricWeakEquivalences (sectionSpaceRestriction (simplicialJoinInl K Δ[0])
        (simplicialOvercategoryProjection (SSet.const z : (Δ[0] : SSet.{u}) ⟶ Y)) (s ≫ F)) := by
  obtain ⟨T, rfl, rfl⟩ := exists_joinInterval t s ht h
  have h₁ := (isColimitDiagram_iff_test _).1 ht (G.app (op ⦋0⦌) z)
  have h₂ := (isColimitDiagram_iff_test _).1 (hF.isColimitDiagram_comp _ ht) z
  rw [Category.assoc] at h₂
  refine (joinInterval_test_iff T _ h₁).trans
    ((isIso_nativePrecomposition_map_iff hF z _).trans ?_)
  rw [Category.assoc, Category.assoc]
  exact (joinInterval_test_iff (T ≫ F) z h₂).symm

end Adjunction

end LocalizationMorphismColimits

end

end HigherToposTheory
