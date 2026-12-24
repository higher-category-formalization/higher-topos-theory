module

public import HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter5.FixedShapeLimitCompletion
public import HigherToposTheory.Chapter6.ZeroToposClassification
public import HigherToposTheory.Chapter5.SmallLeftKanAdjoint

import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import HigherToposTheory.Chapter5.StronglySaturatedEquivalences
import HigherToposTheory.Chapter5.StronglySaturatedPreimages
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import HigherToposTheory.Chapter5.AdjunctionTriangleComponents
import all HigherToposTheory.Chapter5.LocalizationColimits
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.SmallQuasicategoryReplacement
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import all HigherToposTheory.Chapter5.LocallySmallQuasicategories
import all HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import all HigherToposTheory.Chapter4.FullInclusionKanExtension
import HigherToposTheory.Chapter4.PointedLimitSectionCriterion
import HigherToposTheory.Chapter4.LimitSectionCriterion
import HigherToposTheory.Chapter4.ColimitSectionCriterion
import HigherToposTheory.Chapter3.CovariantMappingSimplexComparisons
import HigherToposTheory.Chapter1.GeometricKanComparison
import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
import LeanFormalizations.Quasicategories.FixedSourceArrows
import LeanFormalizations.Quasicategories.EnrichedEquivalence
import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# Small-set locality transfer and limit-cone locality

Reusable small-set locality infrastructure supporting
[HTT Lemmas 5.5.4.17–5.5.4.19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=501)
and [HTT Proposition 6.1.2.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=559).

HTT Lemmas 5.5.4.17–5.5.4.19 conclude that certain full subcategories of presentable
∞-categories are *strongly reflective*. Their proofs identify each subcategory with the
`S`-local objects for a small set `S` of morphisms and then invoke HTT Proposition 5.5.4.15. This
file formalizes only that **small-set locality part** of each lemma; strong reflectivity
additionally needs HTT 5.5.4.15 (and, for 5.5.4.17, HTT 5.5.2.9), which are not on `main`.

- **Locality part of Lemma 5.5.4.17**: `isLocal_rightAdjoint_iff` proves that for a
  quasicategory adjunction `L ⊣ R`, a vertex `d` has `R d` local for `S` if and only if `d`
  is local for `(· ≫ L) '' S`, preserving smallness. The adjunction is taken as given; HTT starts
  from a colimit-preserving functor between presentable ∞-categories and obtains `R` from the
  adjoint functor theorem (HTT Corollary 5.5.2.9).
- **Locality part of Lemma 5.5.4.18**: `isLocal_iUnion_iff` proves that intersecting a
  small family of small-set local subcategories produces the local subcategory of the small
  union; `exists_small_local_set_iInf` packages this for a small family of object properties.
- **Left Kan extension left adjoints in arbitrary universes**:
  `exists_leftKanExtension_leftAdjoint_of_admitsSmallColimits` gives a left adjoint to
  `(pre δ).app D` for any map `δ : A ⟶ B` between `w`-small simplicial sets into a quasicategory
  `D` admitting `w`-small colimits. It is a corollary of the shared construction
  `SmallLeftKanAdjoint.exists_pointwiseLeftKanExtension_leftAdjoint`, whose adjunction is the
  Book's HTT Proposition 4.3.3.7 (`LeftKanExtension.leftKanExtension_isLeftAdjoint`).
- **Locality part of Lemma 5.5.4.19**: `exists_small_local_set_limitConeObjects` proves
  that for any `w`-small shape `K` and any quasicategory `C` admitting `w`-small colimits and
  generated under `w`-small colimits by a `w`-small set of vertices (`HasSmallColimitGenerators`),
  there exists a `w`-small set `S` of edges in `Fun(Δ⁰ ⋆ K, C)` whose `S`-local objects are
  precisely the limit cones (`IsLimitDiagram`); `limitConeObjects_eq_isLocal` restates this for
  the object property `limitConeObjects K C` of `FixedShapeLimitCompletion`, whose
  `exists_fixedShapeLimitCompletion` already gives the reflection onto limit cones when `C` has
  the relevant limits.
-/

public section

open CategoryTheory BraidedCategory CartesianMonoidalCategory Limits MonoidalCategory
  MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (vertex_map)
open HigherToposTheory.LocalEquivalences
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory.SmallSetLocality

noncomputable section

local notation "𝓗" => SimplicialGeometricHomotopyCategory
local notation "𝒬" => toSimplicialGeometricHomotopyCategory
local notation "vtx" => SimplicialMap.homotopyEnrichmentVertex
local notation "preHom" => eHomWhiskerRight 𝓗
local notation "postHom" => eHomWhiskerLeft 𝓗
local notation "hMap" => fun f x y ↦ homotopyHomMap f (x := x) (y := y) rfl rfl

/-! ### Section 1: Equivalence between geometric precomposition and represented edges -/

private theorem hasSimplicialHomotopyInverse_iff_geometric {A B : SSet.{u}}
    [A.KanComplex] [B.KanComplex] (f : A ⟶ B) :
    HasSimplicialHomotopyInverse f ↔ simplicialGeometricWeakEquivalences f :=
  (isIso_toKanHomotopyCategory_map_iff_of_kan f).symm.trans
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).symm

set_option backward.isDefEq.respectTransparency false in
/-- Precomposition on the coherent geometric mapping objects is invertible in the geometric
homotopy category if and only if the represented edge is an equivalence edge in `spaces`. -/
theorem isIso_geometricPrecompose_iff_representedEdge {C : SSet.{u}} [C.Quasicategory]
    (f : (Δ[1] : SSet.{u}) ⟶ C) (z : C _⦋0⦌) :
    IsIso (homotopyHomPrecompose (SimplicialMap.homotopyEnrichmentEdge f) (vtx C z)) ↔
      IsEquivalenceEdge (representedEdge z f) := by
  let a : (Δ[0] : SSet.{u}) ⟶ C := SSet.const z
  let p := simplicialOvercategoryProjection a
  let q := leftJoinExtensionsProjection a
  let d := stdSimplex.δ (1 : Fin 2)
  change IsIso (eHomWhiskerRight 𝓗 (ForgetEnrichment.homOf 𝓗
      (SimplicialMap.homotopyEnrichmentEdge f)) (ForgetEnrichment.of 𝓗 (vtx C z))) ↔ _
  rw [← map_edgePrecomp_eq_eHomWhiskerRight,
    isIso_map_edgePrecomp_iff_representableSectionRestriction,
    ← isIso_nativePrecomposition_iff_representedEdge]
  unfold nativePrecomposition
  rw [isIso_reverseEdgeTransport_iff_geometricRestriction]
  have hp : rightFibrations p :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection a)
  have hq : rightFibrations q := rightFibrations_leftJoinExtensionsProjection a
  let : (sectionSpace p f).KanComplex := sectionSpace_kanComplex_of_rightFibration p hp f
  let : (sectionSpace p (d ≫ f)).KanComplex := sectionSpace_kanComplex_of_rightFibration p hp (d ≫ f)
  let : (sectionSpace q f).KanComplex := sectionSpace_kanComplex_of_rightFibration q hq f
  let : (sectionSpace q (d ≫ f)).KanComplex := sectionSpace_kanComplex_of_rightFibration q hq (d ≫ f)
  have hsec : HasSimplicialHomotopyInverse (sectionSpaceRestriction d p f) ↔
      HasSimplicialHomotopyInverse (sectionSpaceRestriction d q f) := by
    let e := simplicialOvercategoryIsoShared a
    have he : e.hom ≫ q = p := simplicialOvercategoryIsoShared_projection a
    have hcomm : sectionSpaceRestriction d p f ≫
        sectionSpacePostcompose p q e.hom he (d ≫ f) =
        sectionSpacePostcompose p q e.hom he f ≫ sectionSpaceRestriction d q f :=
      sectionSpaceRestriction_postcompose (Over.homMk e.hom he : Over.mk p ⟶ Over.mk q) f d
    let i1 : sectionSpace p f ≅ sectionSpace q f :=
      { hom := sectionSpacePostcompose p q e.hom he f
        inv := sectionSpacePostcompose q p e.inv (by rw [← he, Iso.inv_hom_id_assoc]) f
        hom_inv_id := by
          apply pullback.hom_ext
          · simp only [sectionSpacePostcompose, Category.assoc, pullback.lift_fst,
              pullback.lift_fst_assoc, ← Functor.map_comp, Iso.hom_inv_id, Category.id_comp]
            rw [(CategoryTheory.ihom _).map_id _, Category.comp_id]
          · simp [sectionSpacePostcompose]
        inv_hom_id := by
          apply pullback.hom_ext
          · simp only [sectionSpacePostcompose, Category.assoc, pullback.lift_fst,
              pullback.lift_fst_assoc, ← Functor.map_comp, Iso.inv_hom_id, Category.id_comp]
            rw [(CategoryTheory.ihom _).map_id _, Category.comp_id]
          · simp [sectionSpacePostcompose] }
    let i2 : sectionSpace p (d ≫ f) ≅ sectionSpace q (d ≫ f) :=
      { hom := sectionSpacePostcompose p q e.hom he (d ≫ f)
        inv := sectionSpacePostcompose q p e.inv (by rw [← he, Iso.inv_hom_id_assoc]) (d ≫ f)
        hom_inv_id := by
          apply pullback.hom_ext
          · simp only [sectionSpacePostcompose, Category.assoc, pullback.lift_fst,
              pullback.lift_fst_assoc, ← Functor.map_comp, Iso.hom_inv_id, Category.id_comp]
            rw [(CategoryTheory.ihom _).map_id _, Category.comp_id]
          · simp [sectionSpacePostcompose]
        inv_hom_id := by
          apply pullback.hom_ext
          · simp only [sectionSpacePostcompose, Category.assoc, pullback.lift_fst,
              pullback.lift_fst_assoc, ← Functor.map_comp, Iso.inv_hom_id, Category.id_comp]
            rw [(CategoryTheory.ihom _).map_id _, Category.comp_id]
          · simp [sectionSpacePostcompose] }
    have : IsIso i1.hom := i1.isIso_hom
    have : IsIso i2.hom := i2.isIso_hom
    have hgeo : simplicialGeometricWeakEquivalences (sectionSpaceRestriction d p f) ↔
        simplicialGeometricWeakEquivalences (sectionSpaceRestriction d q f) := by
      rw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ i2.hom,
        show sectionSpaceRestriction d p f ≫ i2.hom = i1.hom ≫ sectionSpaceRestriction d q f from hcomm,
        simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
    exact (hasSimplicialHomotopyInverse_iff_geometric _).trans
      (hgeo.trans (hasSimplicialHomotopyInverse_iff_geometric _).symm)
  exact hsec.trans (hasSimplicialHomotopyInverse_iff_geometric _)

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_eEdge_preHom_iff_representedEdge {C : SSet.{u}} [C.Quasicategory]
    {a b : C _⦋0⦌} (e : Edge a b) (z : C _⦋0⦌) :
    IsIso (preHom (eEdge e) (eVertex C z)) ↔
      IsEquivalenceEdge (representedEdge z (SSet.yonedaEquiv.symm e.edge)) := by
  have aux (f : (Δ[1] : SSet.{u}) ⟶ C) {a b : C _⦋0⦌}
      (ha : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = a)
      (hb : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = b)
      (e : Edge a b) (he : SSet.yonedaEquiv.symm e.edge = f) :
      IsIso (preHom (eEdge e) (eVertex C z)) ↔ IsEquivalenceEdge (representedEdge z f) := by
    subst ha hb
    rw [← isIso_geometricPrecompose_iff_representedEdge f z]
    have hEq : homotopyEnrichmentEdge e = SimplicialMap.homotopyEnrichmentEdge f := by
      have he' : e = edgeOfSimplicialMap f := Edge.ext (by
        have h := congrArg SSet.yonedaEquiv he
        rw [Equiv.apply_symm_apply] at h
        exact h)
      rw [he', homotopyEnrichmentEdge_raw]
    change IsIso (eHomWhiskerRight 𝓗 (ForgetEnrichment.homOf 𝓗 (homotopyEnrichmentEdge e))
      (ForgetEnrichment.of 𝓗 (vtx C z))) ↔ _
    rw [hEq]
    rfl
  exact aux (SSet.yonedaEquiv.symm e.edge) (edgeYoneda_source e) (edgeYoneda_target e) e rfl

/-! ### Section 2: Locality parts of HTT Lemmas 5.5.4.17 and 5.5.4.18 -/

set_option backward.isDefEq.respectTransparency false in
private theorem unitHom_precomp {C D : SSet.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (η : AdjunctionUnitTransformation F G) {a b : C _⦋0⦌} (e : Edge a b) (y : D _⦋0⦌) :
    preHom (eEdge (e.map F)) (eVertex D y) ≫ η.geometricHomMap a y =
      η.geometricHomMap b y ≫ preHom (eEdge e) (eVertex C (G.app (op ⦋0⦌) y)) := by
  let z := eVertex C (G.app (op ⦋0⦌) y)
  have hc : eEdge e ≫ eEdge (η.component b) =
      eEdge (η.component a) ≫ eEdge ((e.map F).map G) := by
    let T := η.toSimplicialObjectHomotopy
    have h := (eEdge_comp (Edge.CompStruct.ofSimplicialObjectHomotopy T e)).trans
      (eEdge_comp (Edge.CompStruct.ofSimplicialObjectHomotopy' T e)).symm
    have hid : e.map (𝟙 C) = e := Edge.ext rfl
    have hcomp : e.map (F ≫ G) = (e.map F).map G := Edge.ext rfl
    simpa only [hid, hcomp, T, AdjunctionUnitTransformation.component] using h
  have hp := congrArg (preHom · z) hc
  rw [eHomWhiskerRight_comp, eHomWhiskerRight_comp] at hp
  rw [AdjunctionUnitTransformation.geometricHomMap_eq, AdjunctionUnitTransformation.geometricHomMap_eq]
  change preHom (eEdge (e.map F)) (eVertex D y) ≫
      hMap G (F.app (op ⦋0⦌) a) y ≫ preHom (eEdge (η.component a)) z =
    (hMap G (F.app (op ⦋0⦌) b) y ≫ preHom (eEdge (η.component b)) z) ≫ preHom (eEdge e) z
  rw [← Category.assoc, preHom_map G, Category.assoc, ← hp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- For a quasicategory adjunction `L ⊣ R`, an edge `f` in `C` is seen as an equivalence by
`R d` if and only if `f ≫ L` is seen as an equivalence by `d`. -/
theorem isEquivalenceEdge_representedEdge_rightAdjoint_iff {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {L : C ⟶ D} {R : D ⟶ C}
    (adj : IsQuasicategoryLeftAdjoint L R) (f : (Δ[1] : SSet.{u}) ⟶ C) (d : D _⦋0⦌) :
    IsEquivalenceEdge (representedEdge (R.app (op ⦋0⦌) d) f) ↔
      IsEquivalenceEdge (representedEdge d (f ≫ L)) := by
  let e := Edge.mk' (SSet.yonedaEquiv f)
  have hf : SSet.yonedaEquiv.symm e.edge = f := Equiv.symm_apply_apply _ _
  have hfL : SSet.yonedaEquiv.symm (e.map L).edge = f ≫ L := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, Edge.map_edge, SSet.yonedaEquiv_comp]
    rfl
  have h1 := isIso_eEdge_preHom_iff_representedEdge e (R.app (op ⦋0⦌) d)
  have h2 := isIso_eEdge_preHom_iff_representedEdge (e.map L) d
  rw [hf] at h1
  rw [hfL] at h2
  rw [← h1, ← h2]
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation L R).1 adj
  let := η.isIso_geometricHomMap hη (C.δ 1 (SSet.yonedaEquiv f)) d
  let := η.isIso_geometricHomMap hη (C.δ 0 (SSet.yonedaEquiv f)) d
  have h := unitHom_precomp η e d
  rw [← isIso_comp_right_iff _ (η.geometricHomMap (C.δ 1 (SSet.yonedaEquiv f)) d), h,
    isIso_comp_left_iff]

/-- **Locality part of HTT Lemma 5.5.4.17 (small-set locality transfer).** For a quasicategory
adjunction `L ⊣ R`, a vertex `d` has `R d` local with respect to `S` if and only if `d` is local
with respect to `(· ≫ L) '' S`. The adjunction is a hypothesis here (HTT obtains `R` from a
colimit-preserving functor via HTT Corollary 5.5.2.9), and strong reflectivity of the preimage
subcategory is not concluded. -/
theorem isLocal_rightAdjoint_iff {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {L : C ⟶ D} {R : D ⟶ C} (adj : IsQuasicategoryLeftAdjoint L R)
    (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) (d : D _⦋0⦌) :
    IsLocal S (R.app (op ⦋0⦌) d) ↔ IsLocal ((· ≫ L) '' S) d := by
  constructor
  · rintro hd _ ⟨f, hf, rfl⟩
    exact (isEquivalenceEdge_representedEdge_rightAdjoint_iff adj f d).1 (hd f hf)
  · intro hd f hf
    exact (isEquivalenceEdge_representedEdge_rightAdjoint_iff adj f d).2 (hd (f ≫ L) ⟨f, hf, rfl⟩)

theorem small_postcomp_image {C D : SSet.{u}} (L : C ⟶ D) (S : Set ((Δ[1] : SSet.{u}) ⟶ C))
    [Small.{w} S] : Small.{w} ((· ≫ L) '' S) :=
  small_image (· ≫ L) S

/-- **Locality part of HTT Lemma 5.5.4.18 (small intersections of local classes).** A vertex is
local for every class `S i` in a family if and only if it is local for the union `⋃ i, S i`.
Strong reflectivity of the intersection is not concluded. -/
theorem isLocal_iUnion_iff {C : SSet.{u}} {ι : Type v}
    (S : ι → Set ((Δ[1] : SSet.{u}) ⟶ C)) (z : C _⦋0⦌) :
    (∀ i, IsLocal (S i) z) ↔ IsLocal (⋃ i, S i) z := by
  simp only [IsLocal, Set.mem_iUnion, forall_exists_index]
  exact ⟨fun h f i hf ↦ h i f hf, fun h i f hf ↦ h f i hf⟩

theorem small_iUnion_edges {C : SSet.{u}} {ι : Type v}
    (S : ι → Set ((Δ[1] : SSet.{u}) ⟶ C)) [Small.{w} ι] [∀ i, Small.{w} (S i)] :
    Small.{w} (⋃ i, S i) :=
  small_iUnion S

/-- **Locality part of HTT Lemma 5.5.4.18 for object properties.** If each member of a
`w`-small family of object properties of `C` is the class of `S i`-local objects for a `w`-small
set `S i` of edges, then their intersection is the class of `S`-local objects for a single
`w`-small set `S`. -/
theorem exists_small_local_set_iInf {C : SSet.{u}} {ι : Type v} [Small.{w} ι]
    (P : ι → ObjectProperty C.HomotopyCategory)
    (hP : ∀ i, ∃ S : Set ((Δ[1] : SSet.{u}) ⟶ C), Small.{w} S ∧
      P i = fun X ↦ IsLocal S (HomotopyCategory.objEquiv X)) :
    ∃ S : Set ((Δ[1] : SSet.{u}) ⟶ C), Small.{w} S ∧
      (fun X ↦ ∀ i, P i X) = fun X ↦ IsLocal S (HomotopyCategory.objEquiv X) := by
  choose S hS hPS using hP
  let : ∀ i, Small.{w} (S i) := hS
  refine ⟨⋃ i, S i, small_iUnion_edges S, ?_⟩
  funext X
  apply propext
  rw [← isLocal_iUnion_iff S]
  exact forall_congr' fun i ↦ by rw [hPS i]

/-- For any fixed vertex `z` of a quasicategory admitting `w`-small colimits, the class of edges
carried to equivalences by `representedEdge z` is strongly saturated. -/
theorem isStronglySaturated_representedEquivalences {C : SSet.{u}} [C.Quasicategory]
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, u} C) (z : C _⦋0⦌) :
    IsStronglySaturated.{u, w}
      (Set.ofPred fun f : (Δ[1] : SSet.{u}) ⟶ C ↦ IsEquivalenceEdge (representedEdge z f)) := by
  let S : Set ((Δ[1] : SSet.{u}) ⟶ C) := Set.ofPred fun g ↦ IsEquivalenceEdge (representedEdge z g)
  have hEq : S = Set.ofPred (IsLocalEquivalence S) := by
    ext f
    exact ⟨fun hf _ hz ↦ hz f hf, fun hf ↦ hf z fun _ hg ↦ hg⟩
  change IsStronglySaturated.{u, w} S
  rw [hEq]
  exact isStronglySaturated_isLocalEquivalence (fun _ hK p ↦ @hC _ hK p) S

/-! ### Section 3: Left Kan extension left adjoints in arbitrary universes -/

/-- Precomposition `(pre δ).app D` along a map between `w`-small simplicial sets admits a left
adjoint whenever the target quasicategory `D` admits `w`-small colimits. This is the existence
part of `SmallLeftKanAdjoint.exists_pointwiseLeftKanExtension_leftAdjoint`, which also records
that the left adjoint is computed by pointwise left Kan extensions; the adjunction is supplied
by the Book's HTT Proposition 4.3.3.7 (`LeftKanExtension.leftKanExtension_isLeftAdjoint`). -/
theorem exists_leftKanExtension_leftAdjoint_of_admitsSmallColimits {A B D : SSet.{u}}
    [FunctorToTypes.Small.{w} A] [FunctorToTypes.Small.{w} B] [D.Quasicategory]
    (δ : A ⟶ B) (hD : PresheafAmbient.AdmitsSmallColimits.{w, u} D) :
    ∃ L : (ihom A).obj D ⟶ (ihom B).obj D,
      IsQuasicategoryLeftAdjoint L ((pre δ).app D) :=
  let ⟨L, hL, _⟩ := SmallLeftKanAdjoint.exists_pointwiseLeftKanExtension_leftAdjoint.{u, w} δ hD
  ⟨L, hL⟩

/-! ### Section 4: Counit locality vs right-adjoint action on mapping spaces -/

/-- The counit arrow functor `E ⟶ Fun(Δ¹, E)` associated to a unit of `R.op ⊣ L.op`. -/
def counitArrowFunctor {E F : SSet.{u}} {L : F ⟶ E} {R : E ⟶ F}
    (ηop : AdjunctionUnitTransformation (opFunctor.map R) (opFunctor.map L)) :
    E ⟶ (ihom (Δ[1] : SSet.{u})).obj E :=
  curry ((β_ (Δ[1] : SSet.{u}) E).hom ≫ ηop.opCounit.h)

/-- The counit edge `(R ≫ L)(e) ⟶ e` at a vertex `e : E _⦋0⦌`. -/
def counitEdge {E F : SSet.{u}} {L : F ⟶ E} {R : E ⟶ F}
    (ηop : AdjunctionUnitTransformation (opFunctor.map R) (opFunctor.map L)) (e : E _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⟶ E :=
  edgeOfArrowVertex ((counitArrowFunctor ηop).app (op ⦋0⦌) e)

theorem counitArrowFunctor_arrowEndpoint_zero {E F : SSet.{u}} {L : F ⟶ E} {R : E ⟶ F}
    (ηop : AdjunctionUnitTransformation (opFunctor.map R) (opFunctor.map L)) :
    counitArrowFunctor ηop ≫ arrowEndpoint E 0 = R ≫ L := by
  rw [counitArrowFunctor, curry_arrowEndpoint, ← Category.assoc,
    show leftCylinderEndpoint 0 E ≫ (β_ (Δ[1] : SSet.{u}) E).hom = SSet.ι₀ by
      apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, SSet.ι₀],
    ηop.opCounit.h₀]

theorem counitArrowFunctor_arrowEndpoint_one {E F : SSet.{u}} {L : F ⟶ E} {R : E ⟶ F}
    (ηop : AdjunctionUnitTransformation (opFunctor.map R) (opFunctor.map L)) :
    counitArrowFunctor ηop ≫ arrowEndpoint E 1 = 𝟙 E := by
  rw [counitArrowFunctor, curry_arrowEndpoint, ← Category.assoc,
    show leftCylinderEndpoint 1 E ≫ (β_ (Δ[1] : SSet.{u}) E).hom = SSet.ι₁ by
      apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, SSet.ι₁],
    ηop.opCounit.h₁]

set_option backward.isDefEq.respectTransparency false in
private theorem counitEdge_eq_component {E F : SSet.{u}} {L : F ⟶ E} {R : E ⟶ F}
    (ηop : AdjunctionUnitTransformation (opFunctor.map R) (opFunctor.map L)) (e : E _⦋0⦌) :
    counitEdge ηop e =
      SSet.yonedaEquiv.symm
        (Edge.ofSimplicialObjectHomotopy ηop.opCounit.toSimplicialObjectHomotopy e).edge := by
  rw [simplicialHomotopy_component_yoneda ηop.opCounit e]
  unfold counitEdge counitArrowFunctor edgeOfArrowVertex
  have h1 : SSet.yonedaEquiv.symm
      ((curry ((β_ (Δ[1] : SSet.{u}) E).hom ≫ ηop.opCounit.h)).app (op ⦋0⦌) e) =
      (SSet.const e : (Δ[0] : SSet.{u}) ⟶ E) ≫
        curry ((β_ (Δ[1] : SSet.{u}) E).hom ≫ ηop.opCounit.h) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  rw [h1, uncurry_natural_left, uncurry_curry, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ ηop.opCounit.h) ?_
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]

private theorem opEdge_opCounit_component {E F : SSet.{u}} {L : F ⟶ E} {R : E ⟶ F}
    (ηop : AdjunctionUnitTransformation (opFunctor.map R) (opFunctor.map L)) (e : E _⦋0⦌) :
    (opEdge (Edge.ofSimplicialObjectHomotopy ηop.opCounit.toSimplicialObjectHomotopy e)).edge =
      (ηop.component (opObjEquiv.symm e)).edge := by
  have h1 := congrArg SSet.yonedaEquiv (simplicialHomotopy_component_yoneda ηop.opCounit e)
  rw [Equiv.apply_symm_apply] at h1
  have h2 := congrArg SSet.yonedaEquiv (ηop.component_yoneda (opObjEquiv.symm e))
  rw [Equiv.apply_symm_apply] at h2
  rw [opEdge_edge, h1, h2]
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
  let s : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  let c := (SSet.const (opObjEquiv.symm e) : (Δ[1] : SSet.{u}) ⟶ E.op).app (op ⦋1⦌) s
  have hLhs : ηop.opCounit.h.app (op ⦋1⦌) (SSet.yonedaEquiv (lift (SSet.const e) (𝟙 Δ[1]))) =
      opObjEquiv (ηop.h.app (op ⦋1⦌)
        (c, opObjEquiv ((stdSimplex.opIso ⦋1⦌).inv.app (op ⦋1⦌) s))) := rfl
  have hRhs : ηop.h.app (op ⦋1⦌)
      (SSet.yonedaEquiv (IntervalCorrespondence.intervalEdge (opObjEquiv.symm e))) =
      ηop.h.app (op ⦋1⦌) (c, s) := rfl
  rw [hLhs, hRhs, Equiv.symm_apply_apply]
  apply congrArg (fun t : (Δ[1] : SSet.{u}) _⦋1⦌ ↦ ηop.h.app (op ⦋1⦌) (c, t))
  apply stdSimplex.ext
  intro j
  rw [stdSimplex.opIso_inv_app_hom_apply, stdSimplex.opObjEquiv_opObjEquiv_symm_apply]
  exact Fin.rev_rev j

set_option backward.isDefEq.respectTransparency false in
private theorem geometricHomOppositeIso_precompose {X : SSet.{u}} {a b c : X _⦋0⦌}
    (p : 𝟙_ 𝓗 ⟶ (vtx X.op (opObjEquiv.symm c) ⟶[𝓗] vtx X.op (opObjEquiv.symm b))) :
    homotopyHomPrecompose p (vtx X.op (opObjEquiv.symm a)) ≫
        (geometricHomOppositeIso a c).hom =
      (geometricHomOppositeIso a b).hom ≫
        homotopyHomPostcompose (vtx X a) (p ≫ (geometricHomOppositeIso b c).hom) := by
  have hOp : ∀ (x y : X _⦋0⦌), (geometricHomOppositeIso x y).hom =
      (homotopyOppositeFunctor X).map (vtx X.op (opObjEquiv.symm y))
        (vtx X.op (opObjEquiv.symm x)) ≫
      eqToHom (congrArg₂ (fun l r : (SimplicialMap.homotopyEnrichment X)ᵒᵖ ↦ l ⟶[𝓗] r)
        (coherentRealization_op_vertex y) (coherentRealization_op_vertex x)) :=
    normalizedOppositeHomMap
  have hpre {C D : Type u} [EnrichedCategory 𝓗 C] [EnrichedCategory 𝓗 D]
      (F : EnrichedFunctor 𝓗 C D) {x₁ x₂ x₃ : C} {y₁ y₂ y₃ : D}
      (h₁ : F.obj x₁ = y₁) (h₂ : F.obj x₂ = y₂) (h₃ : F.obj x₃ = y₃)
      (q : 𝟙_ 𝓗 ⟶ (x₁ ⟶[𝓗] x₂)) :
      homotopyHomPrecompose q x₃ ≫ F.map x₁ x₃ ≫ eqToHom (congrArg₂ (· ⟶[𝓗] ·) h₁ h₃) =
        (F.map x₂ x₃ ≫ eqToHom (congrArg₂ (· ⟶[𝓗] ·) h₂ h₃)) ≫
          homotopyHomPrecompose ((q ≫ F.map x₁ x₂) ≫ eqToHom (congrArg₂ (· ⟶[𝓗] ·) h₁ h₂)) y₃ := by
    subst y₁ y₂ y₃
    have hm := LeanFormalizations.Quasicategories.EnrichedEquivalence.map_precomp F
      (ForgetEnrichment.homOf 𝓗 q) (ForgetEnrichment.of 𝓗 x₃)
    change homotopyHomPrecompose q x₃ ≫ F.map x₁ x₃ =
      F.map x₂ x₃ ≫ homotopyHomPrecompose (q ≫ F.map x₁ x₂) (F.obj x₃) at hm
    simpa only [eqToHom_refl, Category.comp_id] using hm
  have hpre_op {A : Type u} [EnrichedCategory 𝓗 A] {x y z : A} (q : 𝟙_ 𝓗 ⟶ (y ⟶[𝓗] z)) :
      homotopyHomPrecompose (C := Aᵒᵖ) (a := op z) (b := op y) q (op x) =
        homotopyHomPostcompose x q := by
    change (λ_ _).inv ≫ q ▷ _ ≫ eComp 𝓗 (op z) (op y) (op x) =
      (ρ_ _).inv ≫ _ ◁ q ≫ eComp 𝓗 x y z
    rw [eComp_op_eq]
    let K := x ⟶[𝓗] y
    change (λ_ K).inv ≫ q ▷ K ≫ (β_ (y ⟶[𝓗] z) K).hom ≫ eComp 𝓗 x y z =
      (ρ_ K).inv ≫ K ◁ q ≫ eComp 𝓗 x y z
    rw [← tensorHom_id, BraidedCategory.braiding_naturality_assoc, id_tensorHom,
      leftUnitor_inv_braiding_assoc]
  rw [← hpre_op, hOp a c, hOp a b, hOp b c]
  have := hpre (homotopyOppositeFunctor X)
    (coherentRealization_op_vertex c) (coherentRealization_op_vertex b)
    (coherentRealization_op_vertex a) p
  simp only [Category.assoc] at this ⊢
  exact this

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_unit_comp_counit {E F : SSet.{u}} [E.Quasicategory] [F.Quasicategory]
    {L : F ⟶ E} {R : E ⟶ F}
    (η : AdjunctionUnitTransformation L R) (hη : η.IsUnit)
    (ηop : AdjunctionUnitTransformation (opFunctor.map R) (opFunctor.map L))
    (hηop : let _ : E.op.Quasicategory := quasicategory_op; ηop.IsUnit) (e : E _⦋0⦌) :
    let eps : Edge ((R ≫ L).app (op ⦋0⦌) e) e :=
      Edge.ofSimplicialObjectHomotopy ηop.opCounit.toSimplicialObjectHomotopy e
    IsIso (eEdge (η.component (R.app (op ⦋0⦌) e)) ≫ eEdge (eps.map R)) := by
  intro eps
  let : E.op.Quasicategory := quasicategory_op
  let : F.op.Quasicategory := quasicategory_op
  let r_e := R.app (op ⦋0⦌) e
  let lr_e := L.app (op ⦋0⦌) r_e
  let u : eVertex F r_e ⟶ eVertex F r_e := eEdge (η.component r_e) ≫ eEdge (eps.map R)
  let ϕ : (vtx F r_e ⟶[𝓗] vtx F r_e) ⟶ (vtx E lr_e ⟶[𝓗] vtx E e) :=
    hMap L r_e r_e ≫ homotopyHomPostcompose (vtx E lr_e) (homotopyEnrichmentEdge eps)
  have hϕ : IsIso ϕ := by
    have hop := ηop.isIso_geometricHomMap hηop (opObjEquiv.symm e) (opObjEquiv.symm r_e)
    rw [AdjunctionUnitTransformation.geometricHomMap_eq] at hop
    have heps : ηop.component (opObjEquiv.symm e) = opEdge eps :=
      Edge.ext (opEdge_opCounit_component ηop e).symm
    have hNat := geometricHomOppositeIso_naturality L r_e r_e
    have hPre := geometricHomOppositeIso_precompose (a := lr_e) (b := lr_e) (c := e)
      (homotopyEnrichmentEdge (opEdge eps))
    rw [geometricHomOppositeIso_edge] at hPre
    have hComm : (homotopyHomMap (opFunctor.map L)
        (x := opObjEquiv.symm r_e) (y := opObjEquiv.symm r_e) rfl rfl ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge (opEdge eps))
          (vtx E.op (opObjEquiv.symm lr_e))) ≫
        (geometricHomOppositeIso lr_e e).hom =
      (geometricHomOppositeIso r_e r_e).hom ≫ ϕ := by
      rw [Category.assoc, hPre, ← Category.assoc, hNat, Category.assoc]
    have hIsoLeft : IsIso (homotopyHomMap (opFunctor.map L)
        (x := opObjEquiv.symm r_e) (y := opObjEquiv.symm r_e) rfl rfl ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge (opEdge eps))
          (vtx E.op (opObjEquiv.symm lr_e))) := by
      rw [← heps]
      exact hop
    have hIsoComp : IsIso ((geometricHomOppositeIso r_e r_e).hom ≫ ϕ) := by
      rw [← hComm]; infer_instance
    exact IsIso.of_isIso_comp_left (geometricHomOppositeIso r_e r_e).hom ϕ
  let ψ := η.geometricHomMap r_e e
  have hψ : IsIso ψ := η.isIso_geometricHomMap hη r_e e
  let T : (eVertex F r_e ⟶ eVertex F r_e) → (eVertex F r_e ⟶ eVertex F r_e) := fun g ↦ g ≫ u
  have hT_eq (g : eVertex F r_e ⟶ eVertex F r_e) :
      T g = (eHomEquiv 𝓗).symm (eHomEquiv 𝓗 g ≫ (ϕ ≫ ψ)) := by
    obtain ⟨m, hm⟩ := (hoToForgetEnrichmentFF F).map_surjective
      (eqToHom (hoToForgetEnrichment_obj r_e) ≫ g ≫ eqToHom (hoToForgetEnrichment_obj r_e).symm)
    obtain ⟨eg0, rfl⟩ := exists_edge_of_homotopyCategory_hom m
    let eg : Edge r_e r_e := eg0
    have hg : g = eEdge eg := by
      rw [eEdge_eq, hm]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
        eqToHom_trans_assoc, Category.id_comp]
    rw [hg]
    apply (eHomEquiv 𝓗).injective
    rw [Equiv.apply_symm_apply]
    change eHomEquiv 𝓗 (eEdge eg ≫ eEdge (η.component r_e) ≫ eEdge (eps.map R)) =
      eHomEquiv 𝓗 (eEdge eg) ≫
        (hMap L r_e r_e ≫ homotopyHomPostcompose (vtx E lr_e) (homotopyEnrichmentEdge eps)) ≫
        (hMap R lr_e e ≫ preHom (eEdge (η.component r_e)) (eVertex F r_e))
    have hL : eHomEquiv 𝓗 (eEdge eg) ≫ hMap L r_e r_e = eHomEquiv 𝓗 (eEdge (eg.map L)) :=
      homotopyEnrichmentEdge_map L eg
    rw [← Category.assoc (eHomEquiv 𝓗 (eEdge eg)), ← Category.assoc (eHomEquiv 𝓗 (eEdge eg)), hL]
    have hPost : eHomEquiv 𝓗 (eEdge (eg.map L)) ≫
        homotopyHomPostcompose (vtx E lr_e) (homotopyEnrichmentEdge eps) =
        eHomEquiv 𝓗 (eEdge (eg.map L) ≫ eEdge eps) :=
      LeanFormalizations.Quasicategories.EnrichedEquivalence.postcomp 𝓗
        (eEdge (eg.map L)) (eEdge eps)
    rw [hPost]
    have hR : eHomEquiv 𝓗 (eEdge (eg.map L) ≫ eEdge eps) ≫ hMap R lr_e e =
        eHomEquiv 𝓗 (eEdge ((eg.map L).map R) ≫ eEdge (eps.map R)) := by
      have h2 : eHomEquiv 𝓗 (eEdge (eg.map L)) ≫ homotopyHomPostcompose (vtx E lr_e)
          (homotopyEnrichmentEdge eps) ≫ hMap R lr_e e =
          eHomEquiv 𝓗 (eEdge (eg.map L)) ≫ hMap R lr_e lr_e ≫
            homotopyHomPostcompose (vtx F (R.app (op ⦋0⦌) lr_e))
              (homotopyEnrichmentEdge (eps.map R)) := by
        congr 1
        have hnat := normalizedHomPostcompose_naturality (SimplicialMap.homotopyEnrichedFunctor R)
          (a := vtx E lr_e) (b := vtx E lr_e) (c := vtx E e)
          (x := vtx F (R.app (op ⦋0⦌) lr_e)) (y := vtx F (R.app (op ⦋0⦌) lr_e)) (z := vtx F r_e)
          (vertex_map _ _ R lr_e) (vertex_map _ _ R lr_e) (vertex_map _ _ R e)
          (homotopyEnrichmentEdge eps)
        rw [Category.assoc (homotopyEnrichmentEdge eps)] at hnat
        have hepsR : homotopyEnrichmentEdge eps ≫
            ((SimplicialMap.homotopyEnrichedFunctor R).map (vtx E lr_e) (vtx E e) ≫
              eqToHom (congrArg₂ (· ⟶[𝓗] ·) (vertex_map _ _ R lr_e) (vertex_map _ _ R e))) =
            homotopyEnrichmentEdge (eps.map R) := by
          have h := homotopyEnrichmentEdge_map R eps
          change homotopyEnrichmentEdge eps ≫ homotopyHomMap R (x := lr_e) (y := e) rfl rfl = _ at h
          rw [homotopyHomMap_normalize] at h
          exact h
        rw [hepsR] at hnat
        simpa only [homotopyHomMap_normalize] using hnat
      rw [← hPost, Category.assoc, h2, ← Category.assoc]
      have hMapL : eHomEquiv 𝓗 (eEdge (eg.map L)) ≫ hMap R lr_e lr_e =
          eHomEquiv 𝓗 (eEdge ((eg.map L).map R)) :=
        homotopyEnrichmentEdge_map R (eg.map L)
      rw [hMapL]
      exact LeanFormalizations.Quasicategories.EnrichedEquivalence.postcomp 𝓗
        (eEdge ((eg.map L).map R)) (eEdge (eps.map R))
    rw [← Category.assoc (eHomEquiv 𝓗 (eEdge (eg.map L) ≫ eEdge eps)), hR]
    have hPreEq : eHomEquiv 𝓗 (eEdge ((eg.map L).map R) ≫ eEdge (eps.map R)) ≫
        preHom (eEdge (η.component r_e)) (eVertex F r_e) =
        eHomEquiv 𝓗 (eEdge (η.component r_e) ≫ eEdge ((eg.map L).map R) ≫ eEdge (eps.map R)) :=
      LeanFormalizations.Quasicategories.EnrichedEquivalence.precomp 𝓗 (eEdge (η.component r_e))
        (eEdge ((eg.map L).map R) ≫ eEdge (eps.map R))
    rw [hPreEq]
    congr 1
    have hnat : eEdge eg ≫ eEdge (η.component r_e) =
        eEdge (η.component r_e) ≫ eEdge ((eg.map L).map R) := by
      let S := η.toSimplicialObjectHomotopy
      have h := (eEdge_comp (Edge.CompStruct.ofSimplicialObjectHomotopy S eg)).trans
        (eEdge_comp (Edge.CompStruct.ofSimplicialObjectHomotopy' S eg)).symm
      have hid : eg.map (𝟙 F) = eg := Edge.ext rfl
      have hcomp : eg.map (L ≫ R) = (eg.map L).map R := Edge.ext rfl
      simpa only [hid, hcomp, S, AdjunctionUnitTransformation.component] using h
    rw [← Category.assoc, hnat, Category.assoc]
  have hT_bij : Function.Bijective T := by
    have hEq : T = fun g ↦ (eHomEquiv 𝓗).symm (eHomEquiv 𝓗 g ≫ (ϕ ≫ ψ)) := funext hT_eq
    rw [hEq]
    refine ⟨fun a b h ↦ ?_, fun y ↦ ?_⟩
    · apply (eHomEquiv 𝓗).injective
      apply (cancel_mono (ϕ ≫ ψ)).1
      exact (eHomEquiv 𝓗).symm.injective h
    · refine ⟨(eHomEquiv 𝓗).symm (eHomEquiv 𝓗 y ≫ inv (ϕ ≫ ψ)), ?_⟩
      simp
  obtain ⟨v, hv⟩ := hT_bij.2 (𝟙 (eVertex F r_e))
  change v ≫ u = 𝟙 (eVertex F r_e) at hv
  refine ⟨v, ?_, hv⟩
  apply hT_bij.1
  change (u ≫ v) ≫ u = 𝟙 (eVertex F r_e) ≫ u
  rw [Category.assoc, hv, Category.comp_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- An object `p` of `E` is local with respect to the counit edge `ε_e : L(R e) ⟶ e` if and only
if the right adjoint `R : E ⟶ F` induces an isomorphism on geometric Hom objects from `e` to `p`. -/
theorem isEquivalenceEdge_representedEdge_counit_iff_isIso_homotopyHomMap
    {E F : SSet.{u}} [E.Quasicategory] [F.Quasicategory] {L : F ⟶ E} {R : E ⟶ F}
    (adj : IsQuasicategoryLeftAdjoint L R)
    (ηop : AdjunctionUnitTransformation (opFunctor.map R) (opFunctor.map L))
    (hηop : let _ : E.op.Quasicategory := quasicategory_op; ηop.IsUnit) (e p : E _⦋0⦌) :
    IsEquivalenceEdge (representedEdge p (counitEdge ηop e)) ↔
      IsIso (hMap R e p) := by
  let eps : Edge ((R ≫ L).app (op ⦋0⦌) e) e :=
    Edge.ofSimplicialObjectHomotopy ηop.opCounit.toSimplicialObjectHomotopy e
  rw [counitEdge_eq_component, ← isIso_eEdge_preHom_iff_representedEdge eps p]
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation L R).1 adj
  let r_e := R.app (op ⦋0⦌) e
  let r_p := R.app (op ⦋0⦌) p
  let u := eEdge (η.component r_e) ≫ eEdge (eps.map R)
  have hu : IsIso u := isIso_unit_comp_counit η hη ηop hηop e
  let := η.isIso_geometricHomMap hη r_e p
  let := isIso_preHom u (eVertex F r_p)
  have hcomp : preHom (eEdge eps) (eVertex E p) ≫ η.geometricHomMap r_e p =
      hMap R e p ≫ preHom u (eVertex F r_p) := by
    rw [AdjunctionUnitTransformation.geometricHomMap_eq, ← Category.assoc,
      preHom_map R eps p, Category.assoc]
    change hMap R e p ≫ preHom (eEdge (eps.map R)) (eVertex F r_p) ≫
      preHom (eEdge (η.component r_e)) (eVertex F r_p) = _
    rw [← eHomWhiskerRight_comp]
  rw [← isIso_comp_right_iff _ (η.geometricHomMap r_e p), hcomp, isIso_comp_right_iff]

/-! ### Section 5: Limit cones tested by mapping spaces out of constant diagrams -/

private theorem uncurry_const_functionSpaceVertex {T B C : SSet.{u}} (b : B ⟶ C) :
    uncurry (SSet.const (functionSpaceVertexEquiv B C b) : T ⟶ (ihom B).obj C) =
      fst B T ≫ b := by
  have h0 : (SSet.const (functionSpaceVertexEquiv B C b) : T ⟶ (ihom B).obj C) =
      stdSimplex.isTerminalObj₀.from T ≫
        SSet.yonedaEquiv.symm (functionSpaceVertexEquiv B C b) := by
    rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  rw [h0, uncurry_natural_left]
  change (B ◁ stdSimplex.isTerminalObj₀.from T) ≫ uncurry (curry (fst B Δ[0] ≫ b)) = _
  rw [uncurry_curry, ← Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst]

private abbrev swapTensor (B T : SSet.{u}) :
    (Δ[1] : SSet.{u}) ⊗ (B ⊗ T) ≅ B ⊗ ((Δ[1] : SSet.{u}) ⊗ T) :=
  (α_ (Δ[1] : SSet.{u}) B T).symm ≪≫
    whiskerRightIso (β_ (Δ[1] : SSet.{u}) B) T ≪≫
    α_ B (Δ[1] : SSet.{u}) T

private theorem leftCylinderEndpoint_comp_swapTensor (B T : SSet.{u}) (i : Fin 2) :
    leftCylinderEndpoint i (B ⊗ T) ≫ (swapTensor B T).hom =
      B ◁ leftCylinderEndpoint i T := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [swapTensor, leftCylinderEndpoint]
  · apply CartesianMonoidalCategory.hom_ext
    · simp [swapTensor, leftCylinderEndpoint, SSet.comp_const]
    · simp [swapTensor, leftCylinderEndpoint]

private theorem swapTensor_natural_left {A B T : SSet.{u}} (k : A ⟶ B) :
    ((Δ[1] : SSet.{u}) ◁ (k ▷ T)) ≫ (swapTensor B T).hom =
      (swapTensor A T).hom ≫ (k ▷ ((Δ[1] : SSet.{u}) ⊗ T)) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [swapTensor]
  · apply CartesianMonoidalCategory.hom_ext <;> simp [swapTensor]

private theorem swapTensor_natural_right {B S T : SSet.{u}} (k : S ⟶ T) :
    ((Δ[1] : SSet.{u}) ◁ (B ◁ k)) ≫ (swapTensor B T).hom =
      (swapTensor B S).hom ≫ (B ◁ ((Δ[1] : SSet.{u}) ◁ k)) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [swapTensor]
  · apply CartesianMonoidalCategory.hom_ext <;> simp [swapTensor]

private def cylinderMappingFiberConstHom {B C T : SSet.{u}} (y : C _⦋0⦌) (b : B ⟶ C)
    (g : T ⟶ cylinderMappingFiber (functionSpaceVertexEquiv B C (SSet.const y))
      (functionSpaceVertexEquiv B C b)) :
    T ⟶ sectionSpace (fixedSourceArrowsTarget y) b :=
  (sectionSpaceHomEquiv (fixedSourceArrowsTarget y) b T).symm
    ⟨(fixedSourceArrowsHomEquiv y).symm
      ⟨(swapTensor B T).hom ≫ uncurry (cylinderMappingFiberHomEquiv
          (functionSpaceVertexEquiv B C (SSet.const y)) (functionSpaceVertexEquiv B C b) g).val, by
        rw [← Category.assoc, leftCylinderEndpoint_comp_swapTensor, ← uncurry_natural_left,
          (cylinderMappingFiberHomEquiv _ _ g).property.1, uncurry_const_functionSpaceVertex,
          SSet.comp_const]⟩, by
      rw [← fixedSourceArrowsHomEquiv_target, Equiv.apply_symm_apply, ← Category.assoc,
        leftCylinderEndpoint_comp_swapTensor, ← uncurry_natural_left,
        (cylinderMappingFiberHomEquiv _ _ g).property.2, uncurry_const_functionSpaceVertex]⟩

private theorem cylinderMappingFiberConstHom_val {B C T : SSet.{u}} (y : C _⦋0⦌) (b : B ⟶ C)
    (g : T ⟶ cylinderMappingFiber (functionSpaceVertexEquiv B C (SSet.const y))
      (functionSpaceVertexEquiv B C b)) :
    (fixedSourceArrowsHomEquiv y ((sectionSpaceHomEquiv (fixedSourceArrowsTarget y) b T)
      (cylinderMappingFiberConstHom y b g)).val).val =
      (swapTensor B T).hom ≫ uncurry (cylinderMappingFiberHomEquiv _ _ g).val := by
  unfold cylinderMappingFiberConstHom
  simp only [Equiv.apply_symm_apply]

private theorem cylinderMappingFiberConstHom_natural {B C S T : SSet.{u}} (y : C _⦋0⦌) (b : B ⟶ C)
    (k : S ⟶ T) (g : T ⟶ cylinderMappingFiber (functionSpaceVertexEquiv B C (SSet.const y))
      (functionSpaceVertexEquiv B C b)) :
    k ≫ cylinderMappingFiberConstHom y b g = cylinderMappingFiberConstHom y b (k ≫ g) := by
  apply (sectionSpaceHomEquiv _ b S).injective; apply Subtype.ext
  apply (fixedSourceArrowsHomEquiv y).injective; apply Subtype.ext
  rw [sectionSpaceHomEquiv_comp_parameter, fixedSourceArrowsHomEquiv_naturality,
    cylinderMappingFiberConstHom_val, cylinderMappingFiberConstHom_val,
    cylinderMappingFiberHomEquiv_naturality, uncurry_natural_left, ← Category.assoc,
    swapTensor_natural_right, Category.assoc]

private def cylinderMappingFiberConstInv {B C T : SSet.{u}} (y : C _⦋0⦌) (b : B ⟶ C)
    (h : T ⟶ sectionSpace (fixedSourceArrowsTarget y) b) :
    T ⟶ cylinderMappingFiber (functionSpaceVertexEquiv B C (SSet.const y))
      (functionSpaceVertexEquiv B C b) :=
  (cylinderMappingFiberHomEquiv _ _).symm
    ⟨curry ((swapTensor B T).inv ≫
        (fixedSourceArrowsHomEquiv y (sectionSpaceHomEquiv _ b T h).val).val),
      ⟨by
        apply MonoidalClosed.uncurry_injective
        rw [uncurry_natural_left, uncurry_curry, uncurry_const_functionSpaceVertex,
          SSet.comp_const, ← leftCylinderEndpoint_comp_swapTensor, Category.assoc,
          Iso.hom_inv_id_assoc]
        exact (fixedSourceArrowsHomEquiv y _).property, by
        apply MonoidalClosed.uncurry_injective
        rw [uncurry_natural_left, uncurry_curry, uncurry_const_functionSpaceVertex,
          ← leftCylinderEndpoint_comp_swapTensor, Category.assoc, Iso.hom_inv_id_assoc,
          fixedSourceArrowsHomEquiv_target]
        exact (sectionSpaceHomEquiv _ b T h).property⟩⟩

private theorem cylinderMappingFiberConstInv_val {B C T : SSet.{u}} (y : C _⦋0⦌) (b : B ⟶ C)
    (h : T ⟶ sectionSpace (fixedSourceArrowsTarget y) b) :
    (cylinderMappingFiberHomEquiv _ _ (cylinderMappingFiberConstInv y b h)).val =
      curry ((swapTensor B T).inv ≫
        (fixedSourceArrowsHomEquiv y (sectionSpaceHomEquiv _ b T h).val).val) := by
  unfold cylinderMappingFiberConstInv
  simp only [Equiv.apply_symm_apply]

private theorem cylinderMappingFiberConstInv_natural {B C S T : SSet.{u}} (y : C _⦋0⦌) (b : B ⟶ C)
    (k : S ⟶ T) (h : T ⟶ sectionSpace (fixedSourceArrowsTarget y) b) :
    k ≫ cylinderMappingFiberConstInv y b h = cylinderMappingFiberConstInv y b (k ≫ h) := by
  apply (cylinderMappingFiberHomEquiv _ _).injective; apply Subtype.ext
  rw [cylinderMappingFiberHomEquiv_naturality, cylinderMappingFiberConstInv_val,
    cylinderMappingFiberConstInv_val]
  apply MonoidalClosed.uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, uncurry_curry, sectionSpaceHomEquiv_comp_parameter,
    fixedSourceArrowsHomEquiv_naturality]
  have hsw : (B ◁ ((Δ[1] : SSet.{u}) ◁ k)) ≫ (swapTensor B T).inv =
      (swapTensor B S).inv ≫ ((Δ[1] : SSet.{u}) ◁ (B ◁ k)) := by
    rw [Iso.comp_inv_eq, Category.assoc, swapTensor_natural_right, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, hsw, Category.assoc]

private def cylinderMappingFiberConstIso {B C : SSet.{u}} (y : C _⦋0⦌) (b : B ⟶ C) :
    cylinderMappingFiber (functionSpaceVertexEquiv B C (SSet.const y))
        (functionSpaceVertexEquiv B C b) ≅
      sectionSpace (fixedSourceArrowsTarget y) b where
  hom := cylinderMappingFiberConstHom y b (𝟙 _)
  inv := cylinderMappingFiberConstInv y b (𝟙 _)
  hom_inv_id := by
    rw [cylinderMappingFiberConstInv_natural, Category.comp_id]
    apply (cylinderMappingFiberHomEquiv _ _).injective; apply Subtype.ext
    rw [cylinderMappingFiberConstInv_val]
    apply MonoidalClosed.uncurry_injective
    rw [uncurry_curry, cylinderMappingFiberConstHom_val, Iso.inv_hom_id_assoc]
  inv_hom_id := by
    rw [cylinderMappingFiberConstHom_natural, Category.comp_id]
    apply (sectionSpaceHomEquiv _ b _).injective; apply Subtype.ext
    apply (fixedSourceArrowsHomEquiv y).injective; apply Subtype.ext
    rw [cylinderMappingFiberConstHom_val, cylinderMappingFiberConstInv_val, uncurry_curry,
      Iso.hom_inv_id_assoc]

private theorem cylinderMappingFiberConstIso_restriction {A B C : SSet.{u}}
    (i : A ⟶ B) (y : C _⦋0⦌) (b : B ⟶ C) :
    let cyB := functionSpaceVertexEquiv B C (SSet.const y)
    let cbB := functionSpaceVertexEquiv B C b
    let cyA := functionSpaceVertexEquiv A C (SSet.const y)
    let cbA := functionSpaceVertexEquiv A C (i ≫ b)
    have h1 : ((pre i).app C).app (op ⦋0⦌) cyB = cyA :=
      (functionSpaceVertexEquiv_pre i (SSet.const y)).symm.trans
        (congrArg (functionSpaceVertexEquiv A C) (SSet.comp_const i y))
    have h2 : ((pre i).app C).app (op ⦋0⦌) cbB = cbA :=
      (functionSpaceVertexEquiv_pre i b).symm
    cylinderMappingFiberMap ((pre i).app C) cyB cbB ≫
      eqToHom (congrArg₂ cylinderMappingFiber h1 h2) ≫
      (cylinderMappingFiberConstIso y (i ≫ b)).hom =
      (cylinderMappingFiberConstIso y b).hom ≫
        sectionSpaceRestriction i (fixedSourceArrowsTarget y) b := by
  intro cyB cbB cyA cbA h1 h2
  let T := cylinderMappingFiber cyB cbB
  apply (sectionSpaceHomEquiv (fixedSourceArrowsTarget y) (i ≫ b) T).injective
  apply Subtype.ext
  apply (fixedSourceArrowsHomEquiv y).injective
  apply Subtype.ext
  change (fixedSourceArrowsHomEquiv y ((sectionSpaceHomEquiv _ (i ≫ b) T)
      ((cylinderMappingFiberMap ((pre i).app C) cyB cbB ≫
        eqToHom (congrArg₂ cylinderMappingFiber h1 h2)) ≫
        cylinderMappingFiberConstHom y (i ≫ b) (𝟙 _))).val).val =
    (fixedSourceArrowsHomEquiv y ((sectionSpaceHomEquiv _ (i ≫ b) T)
      (cylinderMappingFiberConstHom y b (𝟙 _) ≫
        sectionSpaceRestriction i (fixedSourceArrowsTarget y) b)).val).val
  rw [cylinderMappingFiberConstHom_natural, Category.comp_id, cylinderMappingFiberConstHom_val,
    sectionSpaceHomEquiv_comp_restriction, fixedSourceArrowsHomEquiv_naturality,
    cylinderMappingFiberConstHom_val, ← Category.assoc, swapTensor_natural_left, Category.assoc]
  congr 1
  have hPost : (cylinderMappingFiberHomEquiv cyA cbA
      (cylinderMappingFiberMap ((pre i).app C) cyB cbB ≫
        eqToHom (congrArg₂ cylinderMappingFiber h1 h2))).val =
      (cylinderMappingFiberHomEquiv cyB cbB (𝟙 T)).val ≫ (pre i).app C := by
    have hEq : ∀ {x' y' : ((ihom A).obj C) _⦋0⦌} (hx : ((pre i).app C).app (op ⦋0⦌) cyB = x')
        (hy : ((pre i).app C).app (op ⦋0⦌) cbB = y'),
        (cylinderMappingFiberHomEquiv x' y'
          (cylinderMappingFiberMap ((pre i).app C) cyB cbB ≫
            eqToHom (congrArg₂ cylinderMappingFiber hx hy))).val =
          (cylinderMappingFiberHomEquiv cyB cbB (𝟙 T)).val ≫ (pre i).app C := by
      rintro _ _ rfl rfl
      rw [eqToHom_refl, Category.comp_id]
      simpa only [Category.id_comp] using
        cylinderMappingFiberMap_homEquiv ((pre i).app C) cyB cbB (𝟙 T)
    exact hEq h1 h2
  rw [hPost]
  have hPreUncurry : ∀ {W : SSet.{u}} (f : W ⟶ (ihom B).obj C),
      uncurry (f ≫ (pre i).app C) = (i ▷ W) ≫ uncurry f := by
    intro W f
    apply MonoidalClosed.curry_injective
    rw [curry_uncurry, ← curry_pre_app, curry_uncurry]
  exact hPreUncurry _

set_option backward.isDefEq.respectTransparency false in
private theorem hasSimplicialHomotopyInverse_cylinderMappingFiberMap_iff_isIso_hMap
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y) (x y : X _⦋0⦌) :
    HasSimplicialHomotopyInverse (cylinderMappingFiberMap f x y) ↔ IsIso (hMap f x y) := by
  let : (cylinderMappingFiber x y).KanComplex := cylinderMappingFiber_kanComplex x y
  let : (cylinderMappingFiber (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)).KanComplex :=
    cylinderMappingFiber_kanComplex _ _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  let : (LeanFormalizations.Quasicategories.rightMappingSpace (f.app (op ⦋0⦌) x)
      (f.app (op ⦋0⦌) y)).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  have hB : HasSimplicialHomotopyInverse (cylinderMappingFiberMap f x y) ↔
      HasSimplicialHomotopyInverse (LeanFormalizations.Quasicategories.rightMappingSpaceMap f x y) := by
    rw [hasSimplicialHomotopyInverse_iff_geometric, hasSimplicialHomotopyInverse_iff_geometric,
      simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
      simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
    have hnat := congrArg toKanHomotopyCategory.map (rightMappingSpaceToCylinderFiber_naturality f x y)
    rw [Functor.map_comp, Functor.map_comp] at hnat
    have : IsIso (toKanHomotopyCategory.map (rightMappingSpaceToCylinderFiber x y)) :=
      (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
        (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber x y)
    have : IsIso (toKanHomotopyCategory.map (rightMappingSpaceToCylinderFiber
        (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y))) :=
      (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
        (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber
          (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y))
    rw [← isIso_comp_left_iff (toKanHomotopyCategory.map (rightMappingSpaceToCylinderFiber x y)),
      hnat, isIso_comp_right_iff]
  have hC : HasSimplicialHomotopyInverse
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap f x y) ↔ IsIso (hMap f x y) := by
    have hnat := rightMappingSpaceHomotopyIso_naturality f x y
    have hIso : IsIso ((𝒬).map (LeanFormalizations.Quasicategories.rightMappingSpaceMap f x y)) ↔
        IsIso (hMap f x y) := by
      rw [← isIso_comp_right_iff _ (rightMappingSpaceHomotopyIso _ _).hom, hnat, isIso_comp_left_iff]
    exact (hasSimplicialHomotopyInverse_iff_geometric _).trans
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).trans
        (isIso_geometricMap_iff.symm.trans hIso))
  exact hB.trans hC

set_option backward.isDefEq.respectTransparency false in
/-- A cone `q : Δ⁰ ⋆ K ⟶ C` in a quasicategory `C` is a limit diagram if and only if for every
vertex `y` of `C`, restriction along `K ↪ Δ⁰ ⋆ K` induces an isomorphism on geometric Hom objects
from the constant diagram `const y` to `q`. -/
theorem isLimitDiagram_iff_forall_isIso_homotopyHomMap_const {K C : SSet.{u}} [C.Quasicategory]
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) :
    IsLimitDiagram q ↔
      ∀ y : C _⦋0⦌, IsIso (hMap ((pre (simplicialJoinInr (Δ[0] : SSet.{u}) K)).app C)
        (functionSpaceVertexEquiv (simplicialJoin (Δ[0] : SSet.{u}) K) C (SSet.const y))
        (functionSpaceVertexEquiv (simplicialJoin (Δ[0] : SSet.{u}) K) C q)) := by
  let i := simplicialJoinInr (Δ[0] : SSet.{u}) K
  let r := (pre i).app C
  let : ((ihom (simplicialJoin (Δ[0] : SSet.{u}) K)).obj C).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  rw [isLimitDiagram_iff_representableSectionRestriction]
  refine forall_congr' fun y ↦ ?_
  have h1 := sectionSpaceRestriction_equivalence_iff_of_sectionEquivalence _
    (undercategoryToFixedSource_sectionEquivalence (a := y) rfl) q i
  dsimp only [Over.mk_hom] at h1
  change HasSimplicialHomotopyInverse (sectionSpaceRestriction i
    (simplicialUndercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) q) ↔ _
  rw [h1]
  let cy := functionSpaceVertexEquiv (simplicialJoin (Δ[0] : SSet.{u}) K) C (SSet.const y)
  let cq := functionSpaceVertexEquiv (simplicialJoin (Δ[0] : SSet.{u}) K) C q
  have hLF : leftFibrations (fixedSourceArrowsTarget y) := leftFibrations_fixedSourceArrowsTarget y
  let : (sectionSpace (fixedSourceArrowsTarget y) q).KanComplex :=
    kanComplex_sectionSpace_left hLF q
  let : (sectionSpace (fixedSourceArrowsTarget y) (i ≫ q)).KanComplex :=
    kanComplex_sectionSpace_left hLF (i ≫ q)
  let : (cylinderMappingFiber cy cq).KanComplex := cylinderMappingFiber_kanComplex cy cq
  let : (cylinderMappingFiber (r.app (op ⦋0⦌) cy) (r.app (op ⦋0⦌) cq)).KanComplex :=
    cylinderMappingFiber_kanComplex _ _
  have hA : HasSimplicialHomotopyInverse (sectionSpaceRestriction i (fixedSourceArrowsTarget y) q) ↔
      HasSimplicialHomotopyInverse (cylinderMappingFiberMap r cy cq) := by
    rw [hasSimplicialHomotopyInverse_iff_geometric, hasSimplicialHomotopyInverse_iff_geometric]
    have hcomm := cylinderMappingFiberConstIso_restriction i y q
    rw [← simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso
        (cylinderMappingFiberConstIso y q).hom,
      ← hcomm,
      simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]
  exact hA.trans (hasSimplicialHomotopyInverse_cylinderMappingFiberMap_iff_isIso_hMap r cy cq)

/-! ### Section 6: Small colimit generators and the locality part of HTT Lemma 5.5.4.19 -/

/-- A quasicategory `C` has `w`-small colimit generators if there is a `w`-small set `G` of
vertices of `C` such that every vertex of `C` is equivalent in the homotopy category to the
apex of a `w`-small
colimit cone whose base vertices lie in `G`. -/
@[expose]
def HasSmallColimitGenerators (C : SSet.{u}) : Prop :=
  ∃ (G : Set (C _⦋0⦌)), Small.{w} G ∧
    ∀ x : C _⦋0⦌, ∃ (J : SSet.{u}) (_ : FunctorToTypes.Small.{w} J)
      (c : simplicialRightCone J ⟶ C),
      IsColimitDiagram c ∧
      (∀ j : J _⦋0⦌, (simplicialRightConeDiagram.app J ≫ c).app (op ⦋0⦌) j ∈ G) ∧
      Nonempty (HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex J)) ≅
        HomotopyCategory.mk x)

/-- Every `κ`-accessible quasicategory (`IsKappaAccessibleQuasicategory`) has `w`-small colimit
generators. -/
theorem HasSmallColimitGenerators.of_isKappaAccessibleQuasicategory
    {C : SSet.{u}} {κ : Cardinal.{v}} (hC : IsKappaAccessibleQuasicategory.{u, v, w} C κ) :
    HasSmallColimitGenerators.{u, w} C := by
  obtain ⟨-, B, -, hBsmall, f, -, -, hGen⟩ := hC
  let : Small.{w} (B _⦋0⦌) := hBsmall (op ⦋0⦌)
  refine ⟨Set.range (f.app (op ⦋0⦌)), small_range _, fun x ↦ ?_⟩
  obtain ⟨K, hKsmall, -, d, c, hcd, hcol, hiso⟩ := hGen x
  refine ⟨K, hKsmall, c, hcol, fun j ↦ ?_, hiso⟩
  have hj := ConcreteCategory.congr_hom (NatTrans.congr_app hcd (op ⦋0⦌)) j
  exact ⟨d.app (op ⦋0⦌) j, hj.symm⟩

private theorem small_simplicialLeftCone (K : SSet.{u}) [hK : FunctorToTypes.Small.{w} K] :
    FunctorToTypes.Small.{w} (simplicialJoin (Δ[0] : SSet.{u}) K) :=
  smallJoin
    (fun _ ↦ small_of_injective (f := SSet.stdSimplex.objEquiv) SSet.stdSimplex.objEquiv.injective)
    hK

private theorem admitsSmallColimits_functorCategory {A C : SSet.{u}} [C.Quasicategory]
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, u} C) :
    PresheafAmbient.AdmitsSmallColimits.{w, u} ((ihom A).obj C) := by
  intro K hK d
  obtain ⟨c, hc, hcol⟩ := exists_colimitDiagram_functorSimplicialSet (S := A) (D := C) d
    (fun a ↦ @hC K hK (d ≫ evalAtVertex a C))
  exact ⟨c, hc, hcol⟩

/-- The constant-diagram functor `C ⟶ Fun(A, C)` sending `x` to `const x`. -/
def constDiagramFunctor (A C : SSet.{u}) : C ⟶ (ihom A).obj C :=
  curry (snd A C)

theorem constDiagramFunctor_app_zero (A C : SSet.{u}) (x : C _⦋0⦌) :
    (constDiagramFunctor A C).app (op ⦋0⦌) x = functionSpaceVertexEquiv A C (SSet.const x) := by
  apply SSet.yonedaEquiv.symm.injective
  apply MonoidalClosed.uncurry_injective
  have h1 : SSet.yonedaEquiv.symm ((constDiagramFunctor A C).app (op ⦋0⦌) x) =
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) ≫ constDiagramFunctor A C := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  rw [h1, constDiagramFunctor, uncurry_natural_left, uncurry_curry,
    CartesianMonoidalCategory.whiskerLeft_snd, SSet.comp_const]
  change _ = uncurry (curry (fst A Δ[0] ≫ SSet.const x))
  rw [uncurry_curry, SSet.comp_const]

theorem constDiagramFunctor_evalAtVertex (A C : SSet.{u}) (a : A _⦋0⦌) :
    constDiagramFunctor A C ≫ evalAtVertex a C = 𝟙 C := by
  rw [← Category.id_comp (constDiagramFunctor A C), comp_evalAtVertex, Category.id_comp,
    constDiagramFunctor, uncurry_curry, CartesianMonoidalCategory.lift_snd]

theorem constDiagramFunctor_pre {A B C : SSet.{u}} (i : A ⟶ B) :
    constDiagramFunctor B C ≫ (pre i).app C = constDiagramFunctor A C := by
  apply MonoidalClosed.uncurry_injective
  have hPre : uncurry (constDiagramFunctor B C ≫ (pre i).app C) =
      (i ▷ C) ≫ uncurry (constDiagramFunctor B C) := by
    apply MonoidalClosed.curry_injective
    rw [curry_uncurry, ← curry_pre_app, curry_uncurry]
  rw [hPre, constDiagramFunctor, constDiagramFunctor, uncurry_curry, uncurry_curry,
    CartesianMonoidalCategory.whiskerRight_snd]

private theorem mem_stronglySaturated_of_colimit_and_iso {C E J : SSet.{u}} [C.Quasicategory]
    [E.Quasicategory] {W : Set ((Δ[1] : SSet.{u}) ⟶ E)} (hW : IsStronglySaturated.{u, w} W)
    (Φ : C ⟶ (ihom (Δ[1] : SSet.{u})).obj E) (hJ : FunctorToTypes.Small.{w} J)
    (c : simplicialRightCone J ⟶ C) (hcΦ : IsColimitDiagram (c ≫ Φ))
    (hBase : ∀ j : J _⦋0⦌,
      edgeOfArrowVertex (Φ.app (op ⦋0⦌) ((simplicialRightConeDiagram.app J ≫ c).app (op ⦋0⦌) j)) ∈ W)
    {x : C _⦋0⦌} (hiso : HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex J)) ≅
      HomotopyCategory.mk x) :
    edgeOfArrowVertex (Φ.app (op ⦋0⦌) x) ∈ W := by
  have hApex := hW.colimit hJ hcΦ (fun j ↦ hBase j)
  have hApex' : edgeOfArrowVertex (Φ.app (op ⦋0⦌) (c.app (op ⦋0⦌) (simplicialRightConeVertex J))) ∈ W :=
    hApex
  have hRetOfIso : ∀ {a b : ((ihom (Δ[1] : SSet.{u})).obj E) _⦋0⦌},
      (HomotopyCategory.mk a ≅ HomotopyCategory.mk b) → edgeOfArrowVertex a ∈ W →
        edgeOfArrowVertex b ∈ W := by
    intro a b e ha
    have hRet : IsEdgeRetract (edgeOfArrowVertex b) (edgeOfArrowVertex a) :=
      ⟨Retract.ofIso (eqToIso (congrArg HomotopyCategory.mk (arrowVertex_edgeOfArrowVertex b)) ≪≫
        e.symm ≪≫ eqToIso (congrArg HomotopyCategory.mk (arrowVertex_edgeOfArrowVertex a)).symm)⟩
    exact hW.mem_of_isEdgeRetract hRet ha
  exact hRetOfIso ((SSet.mapHomotopyCategory Φ).mapIso hiso) hApex'

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Locality part of HTT Lemma 5.5.4.19 (small-set locality of limit cones).**
Let `K` be a `w`-small simplicial set, and let `C` be a quasicategory admitting `w`-small colimits
with a `w`-small colimit-generating set of vertices. Then there exists a `w`-small set `S` of
edges in `Fun(Δ⁰ ⋆ K, C)` such that a cone `p : Δ⁰ ⋆ K ⟶ C` is a limit diagram if and only if it
is `S`-local. Strong reflectivity of the limit cones (which HTT deduces from HTT 5.5.4.15) is not
concluded. -/
theorem exists_small_local_set_limitConeObjects {K C : SSet.{u}}
    [FunctorToTypes.Small.{w} K] [C.Quasicategory]
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, u} C)
    (hGen : HasSmallColimitGenerators.{u, w} C) :
    ∃ S : Set ((Δ[1] : SSet.{u}) ⟶ (ihom (simplicialJoin (Δ[0] : SSet.{u}) K)).obj C),
      Small.{w} S ∧
      ∀ p : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C,
        IsLimitDiagram p ↔ IsLocal S (functionSpaceVertexEquiv _ C p) := by
  let Kcone := simplicialJoin (Δ[0] : SSet.{u}) K
  let ι : K ⟶ Kcone := simplicialJoinInr (Δ[0] : SSet.{u}) K
  let E := (ihom Kcone).obj C
  let F := (ihom K).obj C
  let r : E ⟶ F := (pre ι).app C
  let : FunctorToTypes.Small.{w} Kcone := small_simplicialLeftCone K
  let : E.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : F.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : E.op.Quasicategory := quasicategory_op
  let : F.op.Quasicategory := quasicategory_op
  have hEcol : PresheafAmbient.AdmitsSmallColimits.{w, u} E :=
    admitsSmallColimits_functorCategory hC
  obtain ⟨L, hAdj⟩ := exists_leftKanExtension_leftAdjoint_of_admitsSmallColimits.{u, w} ι hC
  obtain ⟨ηop, hηop⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation
    (opFunctor.map r) (opFunctor.map L)).1 hAdj.op
  let Φ : C ⟶ (ihom (Δ[1] : SSet.{u})).obj E :=
    constDiagramFunctor Kcone C ≫ counitArrowFunctor ηop
  obtain ⟨G, hGsmall, hGgen⟩ := hGen
  let : Small.{w} G := hGsmall
  let S : Set ((Δ[1] : SSet.{u}) ⟶ E) :=
    (fun g : C _⦋0⦌ ↦ edgeOfArrowVertex (Φ.app (op ⦋0⦌) g)) '' G
  refine ⟨S, small_image _ G, fun p ↦ ?_⟩
  let vp := functionSpaceVertexEquiv Kcone C p
  have hTest (x : C _⦋0⦌) :
      IsEquivalenceEdge (representedEdge vp (edgeOfArrowVertex (Φ.app (op ⦋0⦌) x))) ↔
        IsIso (hMap r (functionSpaceVertexEquiv Kcone C (SSet.const x)) vp) := by
    change IsEquivalenceEdge (representedEdge vp
      (counitEdge ηop ((constDiagramFunctor Kcone C).app (op ⦋0⦌) x))) ↔ _
    rw [constDiagramFunctor_app_zero]
    exact isEquivalenceEdge_representedEdge_counit_iff_isIso_homotopyHomMap hAdj ηop hηop _ vp
  rw [isLimitDiagram_iff_forall_isIso_homotopyHomMap_const]
  constructor
  · rintro hp _ ⟨g, _, rfl⟩
    exact (hTest g).2 (hp g)
  · intro hp x
    rw [← hTest x]
    obtain ⟨J, hJsmall, c, hcol, hBaseG, ⟨hiso⟩⟩ := hGgen x
    let : FunctorToTypes.Small.{w} J := hJsmall
    have hcΦ_col : IsColimitDiagram (c ≫ Φ) := by
      have evalExists : ∀ i : (Δ[1] : SSet.{u}) _⦋0⦌,
          ∃ q' : simplicialRightCone J ⟶ E,
            simplicialRightConeDiagram.app J ≫ q' =
              (simplicialRightConeDiagram.app J ≫ (c ≫ Φ)) ≫ evalAtVertex i E ∧
              IsColimitDiagram q' :=
        fun i ↦ @hEcol J hJsmall _
      apply (isColimitDiagram_functorSimplicialSet_iff (c ≫ Φ) evalExists).2
      intro v
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      have hEv : evalAtVertex (stdSimplex.obj₀Equiv.symm i) E = arrowEndpoint E i := rfl
      rw [Category.assoc, hEv]
      fin_cases i
      · change IsColimitDiagram (c ≫ Φ ≫ arrowEndpoint E 0)
        have hEq0 : Φ ≫ arrowEndpoint E 0 = constDiagramFunctor K C ≫ L := by
          dsimp only [Φ]
          rw [Category.assoc, counitArrowFunctor_arrowEndpoint_zero, ← Category.assoc,
            constDiagramFunctor_pre]
        rw [hEq0, ← Category.assoc]
        apply hAdj.isColimitDiagram_comp
        have evalF : ∀ k : K _⦋0⦌,
            ∃ q' : simplicialRightCone J ⟶ C,
              simplicialRightConeDiagram.app J ≫ q' =
                (simplicialRightConeDiagram.app J ≫ (c ≫ constDiagramFunctor K C)) ≫
                  evalAtVertex k C ∧ IsColimitDiagram q' :=
          fun k ↦ @hC J hJsmall _
        apply (isColimitDiagram_functorSimplicialSet_iff (c ≫ constDiagramFunctor K C) evalF).2
        intro k
        rw [Category.assoc, constDiagramFunctor_evalAtVertex, Category.comp_id]
        exact hcol
      · change IsColimitDiagram (c ≫ Φ ≫ arrowEndpoint E 1)
        have hEq1 : Φ ≫ arrowEndpoint E 1 = constDiagramFunctor Kcone C := by
          dsimp only [Φ]
          rw [Category.assoc, counitArrowFunctor_arrowEndpoint_one, Category.comp_id]
        rw [hEq1]
        have evalE : ∀ k : Kcone _⦋0⦌,
            ∃ q' : simplicialRightCone J ⟶ C,
              simplicialRightConeDiagram.app J ≫ q' =
                (simplicialRightConeDiagram.app J ≫ (c ≫ constDiagramFunctor Kcone C)) ≫
                  evalAtVertex k C ∧ IsColimitDiagram q' :=
          fun k ↦ @hC J hJsmall _
        apply (isColimitDiagram_functorSimplicialSet_iff (c ≫ constDiagramFunctor Kcone C) evalE).2
        intro k
        rw [Category.assoc, constDiagramFunctor_evalAtVertex, Category.comp_id]
        exact hcol
    exact mem_stronglySaturated_of_colimit_and_iso
      (isStronglySaturated_representedEquivalences hEcol vp) Φ hJsmall c hcΦ_col
      (fun j ↦ hp _ ⟨_, hBaseG j, rfl⟩) hiso

/-- `exists_small_local_set_limitConeObjects` stated for the object property
`limitConeObjects K C` of `FixedShapeLimitCompletion` (the limit cones in `Fun(Δ⁰ ⋆ K, C)`):
it is the class of `S`-local objects for a `w`-small set `S` of edges. -/
theorem limitConeObjects_eq_isLocal {K C : SSet.{u}}
    [FunctorToTypes.Small.{w} K] [C.Quasicategory]
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, u} C)
    (hGen : HasSmallColimitGenerators.{u, w} C) :
    ∃ S : Set ((Δ[1] : SSet.{u}) ⟶ (ihom (simplicialJoin (Δ[0] : SSet.{u}) K)).obj C),
      Small.{w} S ∧
      limitConeObjects K C = fun X ↦ IsLocal S (HomotopyCategory.objEquiv X) := by
  obtain ⟨S, hS, hLim⟩ := exists_small_local_set_limitConeObjects.{u, w} (K := K) hC hGen
  refine ⟨S, hS, ?_⟩
  funext X
  apply propext
  change IsLimitDiagram _ ↔ _
  rw [hLim, Equiv.apply_symm_apply]

end

end HigherToposTheory.SmallSetLocality
