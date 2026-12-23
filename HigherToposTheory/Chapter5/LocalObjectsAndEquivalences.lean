module

public import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
public import HigherToposTheory.Chapter5.LocalizationLeftAdjoints
public import HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences

import all HigherToposTheory.Chapter5.FactorizationSystems
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.Localizations
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import LeanFormalizations.Quasicategories.CylinderMappingFiber

/-!
# S-local objects and S-local equivalences

[HTT Definition 5.5.4.1, April 9, 2017, printed p. 473](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=491).

Let `C` be an `∞`-category (`[C.Quasicategory]`) and `S` a collection of morphisms of `C`.
* An object `Z` of `C` is **`S`-local** (`IsSLocalObject S Z`) if for every morphism `s : X → Y`
  in `S`, precomposition with `s` induces an isomorphism `Map_C(Y, Z) → Map_C(X, Z)` in the
  homotopy category `H` of spaces.
* A morphism `f : X → Y` of `C` is an **`S`-equivalence** (`IsSEquivalence S f`) if for every
  `S`-local object `Z`, precomposition with `f` induces an isomorphism
  `Map_C(Y, Z) → Map_C(X, Z)` in `H`.

To avoid a parallel copy of definitions across the Book, `IsSLocalObject` and `IsSEquivalence` are
thin abbreviations for `LocalEquivalences.IsLocal` and `LocalEquivalences.IsLocalEquivalence`
(introduced in `HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences` for HTT Lemma
5.5.4.11). This module establishes their exact equivalence with:
1. reverse edge transport on right mapping spaces (`LocalEquivalences.nativePrecomposition`),
2. precomposition in the homotopy-enriched category over `SimplicialGeometricHomotopyCategory`
   (`eHomWhiskerRight`),
3. the indexed-family locality predicate `LocalizationLeftAdjoints.IsLocal` (HTT Proposition
   5.5.4.20), and
4. `arrowsInvertedBy` and `IsLocalizationMorphism` (HTT Definition 5.2.7.6).

It also proves the basic structural properties directly from Definition 5.5.4.1 without any
colimit or presentability hypotheses on `C`: equivalence invariance of `S`-local objects,
containment of `S` and of all equivalences of `C`, 2-out-of-3, retract and homotopy stability of
`S`-equivalences, Yoneda detection of equivalences between `S`-local objects, and the
antitone/closure Galois connection between sets of morphisms and sets of local objects.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open HigherToposTheory.LocalEquivalences LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "vtx" => SimplicialMap.homotopyEnrichmentVertex
local notation "preHom" => eHomWhiskerRight H
local notation "ho" => SSet.HomotopyCategory.homMk

variable {C : SSet.{u}}

/-! ### Definitions (HTT Definition 5.5.4.1) -/

/-- **HTT Definition 5.5.4.1 (1)**
([April 9, 2017, printed p. 473](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=491)).
An object `z` of an `∞`-category `C` is `S`-local if for every morphism `s ∈ S`, precomposition
with `s` induces an equivalence of mapping spaces into `z`.

This is a thin abbreviation for `LocalEquivalences.IsLocal` so that all Book results share a single
underlying definition. -/
abbrev IsSLocalObject (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) (z : C _⦋0⦌) : Prop :=
  LocalEquivalences.IsLocal S z

/-- **HTT Definition 5.5.4.1 (2)**
([April 9, 2017, printed p. 473](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=491)).
A morphism `f` of an `∞`-category `C` is an `S`-equivalence if for every `S`-local object `z`,
precomposition with `f` induces an equivalence of mapping spaces into `z`.

This is a thin abbreviation for `LocalEquivalences.IsLocalEquivalence` so that all Book results
share a single underlying definition. -/
abbrev IsSEquivalence (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) (f : (Δ[1] : SSet.{u}) ⟶ C) : Prop :=
  LocalEquivalences.IsLocalEquivalence S f

/-- The object property on `hC` picking out the `S`-local objects of `C`. -/
@[expose]
def localObjectProperty (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) :
    ObjectProperty C.HomotopyCategory :=
  fun z ↦ IsSLocalObject S (SSet.HomotopyCategory.objEquiv z)

/-- The full subcategory of `C` spanned by the `S`-local objects. -/
abbrev localObjectsSubcategory (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) : C.Subcomplex :=
  fullSubcategory C (localObjectProperty S)

@[simp]
theorem localObjectProperty_mk (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) (z : C _⦋0⦌) :
    localObjectProperty S (SSet.HomotopyCategory.mk z) ↔ IsSLocalObject S z :=
  Iff.rfl

@[simp]
theorem mem_localObjectsSubcategory_zero (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) (z : C _⦋0⦌) :
    z ∈ (localObjectsSubcategory S).obj (op ⦋0⦌) ↔ IsSLocalObject S z :=
  mem_fullSubcategory_obj_zero (localObjectProperty S) z

/-! ### Exact comparisons with existing Book characterizations -/

theorem isSLocalObject_iff_isLocal (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) (z : C _⦋0⦌) :
    IsSLocalObject S z ↔ LocalEquivalences.IsLocal S z :=
  Iff.rfl

theorem isSEquivalence_iff_isLocalEquivalence (S : Set ((Δ[1] : SSet.{u}) ⟶ C))
    (f : (Δ[1] : SSet.{u}) ⟶ C) :
    IsSEquivalence S f ↔ LocalEquivalences.IsLocalEquivalence S f :=
  Iff.rfl

/-- `S`-locality in terms of reverse edge transport (`nativePrecomposition`) on right mapping
spaces into `z`. -/
theorem isSLocalObject_iff_nativePrecomposition [C.Quasicategory]
    (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) (z : C _⦋0⦌) :
    IsSLocalObject S z ↔ ∀ s ∈ S, IsIso (nativePrecomposition z s) :=
  isLocal_iff_nativePrecomposition S z

/-- `S`-equivalences in terms of reverse edge transport (`nativePrecomposition`) on right mapping
spaces into every `S`-local object. -/
theorem isSEquivalence_iff_nativePrecomposition [C.Quasicategory]
    (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) (f : (Δ[1] : SSet.{u}) ⟶ C) :
    IsSEquivalence S f ↔
      ∀ z, (∀ s ∈ S, IsIso (nativePrecomposition z s)) → IsIso (nativePrecomposition z f) :=
  isLocalEquivalence_iff_nativePrecomposition S f

private theorem isEquivalenceEdge_representedEdge_iff_eHomWhiskerRight [C.Quasicategory]
    (z : C _⦋0⦌) (f : (Δ[1] : SSet.{u}) ⟶ C) :
    IsEquivalenceEdge (representedEdge z f) ↔
      IsIso (preHom (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge f))
        (ForgetEnrichment.of H (vtx C z))) :=
  (isIso_nativePrecomposition_iff_representedEdge z f).symm.trans
    (isIso_nativePrecomposition_iff_isIso_eHomWhiskerRight z f)

/-- `S`-locality in terms of precomposition `Map_C(Y, Z) ⟶ Map_C(X, Z)` in the homotopy category
`H` of spaces (HTT Definition 5.5.4.1). -/
theorem isSLocalObject_iff_eHomWhiskerRight [C.Quasicategory]
    (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) (z : C _⦋0⦌) :
    IsSLocalObject S z ↔
      ∀ s ∈ S, IsIso (preHom (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge s))
        (ForgetEnrichment.of H (vtx C z))) := by
  unfold IsSLocalObject LocalEquivalences.IsLocal
  simp only [isEquivalenceEdge_representedEdge_iff_eHomWhiskerRight]

/-- `S`-equivalences in terms of precomposition `Map_C(Y, Z) ⟶ Map_C(X, Z)` in the homotopy
category `H` of spaces (HTT Definition 5.5.4.1). -/
theorem isSEquivalence_iff_eHomWhiskerRight [C.Quasicategory]
    (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) (f : (Δ[1] : SSet.{u}) ⟶ C) :
    IsSEquivalence S f ↔
      ∀ z, IsSLocalObject S z →
        IsIso (preHom (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge f))
          (ForgetEnrichment.of H (vtx C z))) := by
  unfold IsSEquivalence LocalEquivalences.IsLocalEquivalence
  simp only [isEquivalenceEdge_representedEdge_iff_eHomWhiskerRight]

private theorem isIso_eHomWhiskerRight_edge_iff [C.Quasicategory]
    {a b a' b' : C _⦋0⦌} (e : SSet.Edge a b) (e' : SSet.Edge a' b') (he : e.edge = e'.edge)
    (z : C _⦋0⦌) :
    IsIso (preHom (eEdge e) (eVertex C z)) ↔ IsIso (preHom (eEdge e') (eVertex C z)) := by
  have ha : a = a' := by rw [← e.src_eq, he, e'.src_eq]
  have hb : b = b' := by rw [← e.tgt_eq, he, e'.tgt_eq]
  subst ha hb
  rw [Edge.ext he]

private theorem isEquivalenceEdge_representedEdge_iff_eEdge [C.Quasicategory]
    (z : C _⦋0⦌) (f : (Δ[1] : SSet.{u}) ⟶ C) :
    IsEquivalenceEdge (representedEdge z f) ↔
      IsIso (preHom (eEdge (edgeOfSimplicialMap f)) (eVertex C z)) := by
  rw [isEquivalenceEdge_representedEdge_iff_eHomWhiskerRight]
  unfold eEdge eVertex
  rw [homotopyEnrichmentEdge_raw]

/-- Compatibility with `LocalizationLeftAdjoints.IsLocal` (HTT Proposition 5.5.4.20) for an indexed
family of morphisms `S : J → (Δ[1] ⟶ C)`. -/
theorem isSLocalObject_range_iff_localizationLeftAdjoints [C.Quasicategory] {J : Type v}
    (S : J → ((Δ[1] : SSet.{u}) ⟶ C)) (z : C _⦋0⦌) :
    IsSLocalObject (Set.range S) z ↔ LocalizationLeftAdjoints.IsLocal S z := by
  rw [isSLocalObject_iff_eHomWhiskerRight]
  unfold LocalizationLeftAdjoints.IsLocal homotopyHomPrecompose
  constructor
  · intro h j
    have hj := h (S j) ⟨j, rfl⟩
    rw [← homotopyEnrichmentEdge_raw] at hj
    exact (isIso_eHomWhiskerRight_edge_iff (edgeOfSimplicialMap (S j))
      (Edge.mk' (SSet.yonedaEquiv (S j))) rfl z).1 hj
  · rintro h _ ⟨j, rfl⟩
    rw [← homotopyEnrichmentEdge_raw]
    exact (isIso_eHomWhiskerRight_edge_iff (edgeOfSimplicialMap (S j))
      (Edge.mk' (SSet.yonedaEquiv (S j))) rfl z).2 (h j)

/-- The `S`-equivalences are precisely the arrows inverted by the `S`-local objects. -/
theorem sEquivalences_eq_arrowsInvertedBy (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) :
    {f | IsSEquivalence S f} = arrowsInvertedBy (localObjectProperty S) := by
  ext f
  rfl

/-- Compatibility with `IsLocalizationMorphism` (HTT Definition 5.2.7.6): a morphism `f` is a
localization with respect to the `S`-local objects if and only if its target is `S`-local and `f`
is an `S`-equivalence. -/
theorem isLocalizationMorphism_localObjectProperty_iff [C.Quasicategory]
    (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) (f : (Δ[1] : SSet.{u}) ⟶ C) :
    IsLocalizationMorphism (localObjectProperty S) f ↔
      IsSLocalObject S (edgeTarget f) ∧ IsSEquivalence S f :=
  isLocalizationMorphism_iff_mem_arrowsInvertedBy (localObjectProperty S) f

/-! ### Equivalence invariance of `S`-local objects -/

/-- If `z ≅ z'` in the homotopy category `hC` and `z` is `S`-local, then `z'` is `S`-local. -/
theorem IsSLocalObject.of_iso [C.Quasicategory] {S : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    {z z' : C _⦋0⦌} (e : SSet.HomotopyCategory.mk z ≅ SSet.HomotopyCategory.mk z')
    (hz : IsSLocalObject S z) : IsSLocalObject S z' := by
  rw [isSLocalObject_iff_eHomWhiskerRight] at hz ⊢
  intro s hs
  have := hz s hs
  exact isIso_preHom_of_targetIso _ (enrichedVertexIso e)

/-- `S`-locality is invariant under isomorphism in the homotopy category `hC`. -/
theorem isSLocalObject_iff_of_iso [C.Quasicategory] {S : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    {z z' : C _⦋0⦌} (e : SSet.HomotopyCategory.mk z ≅ SSet.HomotopyCategory.mk z') :
    IsSLocalObject S z ↔ IsSLocalObject S z' :=
  ⟨IsSLocalObject.of_iso e, IsSLocalObject.of_iso e.symm⟩

/-- The property of being `S`-local is closed under isomorphisms in `hC`. -/
theorem isClosedUnderIsomorphisms_localObjectProperty [C.Quasicategory]
    (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) :
    (localObjectProperty S).IsClosedUnderIsomorphisms where
  of_iso := by
    intro X Y e hX
    induction X using SSet.HomotopyCategory.rec with
    | mk x =>
      induction Y using SSet.HomotopyCategory.rec with
      | mk y =>
        exact IsSLocalObject.of_iso e hX

/-! ### Basic membership and equivalences -/

/-- Every morphism in `S` is an `S`-equivalence. -/
theorem isSEquivalence_of_mem {S : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    {s : (Δ[1] : SSet.{u}) ⟶ C} (hs : s ∈ S) : IsSEquivalence S s :=
  fun _ hz ↦ hz s hs

/-- Every equivalence in `C` is an `S`-equivalence (for any quasicategory `C`, with no colimit
assumptions). -/
theorem isSEquivalence_of_isEquivalenceEdge [C.Quasicategory]
    (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) {f : (Δ[1] : SSet.{u}) ⟶ C} (hf : IsEquivalenceEdge f) :
    IsSEquivalence S f := by
  intro z _
  rw [isEquivalenceEdge_representedEdge_iff_eEdge]
  have hf' : IsIso (ho (edgeOfSimplicialMap f)) :=
    isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv f)) (edgeOfSimplicialMap f) rfl hf
  have : IsIso (eEdge (edgeOfSimplicialMap f)) := (isIso_eEdge_iff _).2 hf'
  exact isIso_preHom _ _

/-- The `∅`-equivalences are precisely the equivalences of `C`. -/
theorem isSEquivalence_empty_iff [C.Quasicategory] (f : (Δ[1] : SSet.{u}) ⟶ C) :
    IsSEquivalence ∅ f ↔ IsEquivalenceEdge f :=
  ⟨isEquivalenceEdge_of_isLocalEquivalence_empty, isSEquivalence_of_isEquivalenceEdge ∅⟩

/-! ### 2-out-of-3, homotopy invariance, and retract stability -/

private theorem twoOfThree_representedEdge [C.Quasicategory] (z : C _⦋0⦌)
    (σ : (Δ[2] : SSet.{u}) ⟶ C) :
    (IsEquivalenceEdge (representedEdge z (stdSimplex.δ 2 ≫ σ)) →
      IsEquivalenceEdge (representedEdge z (stdSimplex.δ 0 ≫ σ)) →
      IsEquivalenceEdge (representedEdge z (stdSimplex.δ 1 ≫ σ))) ∧
    (IsEquivalenceEdge (representedEdge z (stdSimplex.δ 2 ≫ σ)) →
      IsEquivalenceEdge (representedEdge z (stdSimplex.δ 1 ≫ σ)) →
      IsEquivalenceEdge (representedEdge z (stdSimplex.δ 0 ≫ σ))) ∧
    (IsEquivalenceEdge (representedEdge z (stdSimplex.δ 0 ≫ σ)) →
      IsEquivalenceEdge (representedEdge z (stdSimplex.δ 1 ≫ σ)) →
      IsEquivalenceEdge (representedEdge z (stdSimplex.δ 2 ≫ σ))) := by
  have hv (i : Fin 3) (j : Fin 2) :
      (Δ[2] : SSet.{u}).δ j (SSet.yonedaEquiv (stdSimplex.δ i)) =
        stdSimplex.obj₀Equiv.symm ((SimplexCategory.δ i).toOrderHom j.rev) := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]
    fin_cases i <;> fin_cases j <;> apply stdSimplex.ext <;>
      intro k <;> fin_cases k <;> rfl
  let e₀₁ : (Δ[2] : SSet.{u}).Edge (stdSimplex.obj₀Equiv.symm 0) (stdSimplex.obj₀Equiv.symm 1) :=
    SSet.Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 2)) (hv 2 1) (hv 2 0)
  let e₁₂ : (Δ[2] : SSet.{u}).Edge (stdSimplex.obj₀Equiv.symm 1) (stdSimplex.obj₀Equiv.symm 2) :=
    SSet.Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 0)) (hv 0 1) (hv 0 0)
  let e₀₂ : (Δ[2] : SSet.{u}).Edge (stdSimplex.obj₀Equiv.symm 0) (stdSimplex.obj₀Equiv.symm 2) :=
    SSet.Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 1)) (hv 1 1) (hv 1 0)
  have hδ (i : Fin 3) :
      (Δ[2] : SSet.{u}).δ i (SSet.yonedaEquiv (𝟙 _)) = SSet.yonedaEquiv (stdSimplex.δ i) := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, Category.comp_id]
  let α : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂ :=
    SSet.Edge.CompStruct.mk (SSet.yonedaEquiv (𝟙 (Δ[2] : SSet.{u}))) (hδ 2) (hδ 0) (hδ 1)
  have hEdge (i : Fin 3) {x y : (Δ[2] : SSet.{u}) _⦋0⦌} (e : (Δ[2] : SSet.{u}).Edge x y)
      (he : e.edge = SSet.yonedaEquiv (stdSimplex.δ i)) :
      IsEquivalenceEdge (representedEdge z (stdSimplex.δ i ≫ σ)) ↔
        IsIso (preHom (eEdge (e.map σ)) (eVertex C z)) := by
    rw [isEquivalenceEdge_representedEdge_iff_eEdge]
    refine isIso_eHomWhiskerRight_edge_iff (edgeOfSimplicialMap (stdSimplex.δ i ≫ σ)) (e.map σ) ?_ z
    change SSet.yonedaEquiv (stdSimplex.δ i ≫ σ) = σ.app (op ⦋1⦌) e.edge
    rw [he, SSet.yonedaEquiv_comp]
  rw [hEdge 2 e₀₁ rfl, hEdge 0 e₁₂ rfl, hEdge 1 e₀₂ rfl]
  have hcomp : preHom (eEdge (e₀₂.map σ)) (eVertex C z) =
      preHom (eEdge (e₁₂.map σ)) (eVertex C z) ≫ preHom (eEdge (e₀₁.map σ)) (eVertex C z) := by
    rw [← eEdge_comp (α.map σ), eHomWhiskerRight_comp]
  rw [hcomp]
  exact ⟨fun _ _ ↦ inferInstance,
    fun _ _ ↦ IsIso.of_isIso_comp_right (preHom (eEdge (e₁₂.map σ)) (eVertex C z))
      (preHom (eEdge (e₀₁.map σ)) (eVertex C z)),
    fun _ _ ↦ IsIso.of_isIso_comp_left (preHom (eEdge (e₁₂.map σ)) (eVertex C z))
      (preHom (eEdge (e₀₁.map σ)) (eVertex C z))⟩

/-- **2-out-of-3** for `S`-equivalences on any 2-simplex of `C` (with no colimit assumptions). -/
theorem isSEquivalence_twoOfThree [C.Quasicategory]
    (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) (σ : (Δ[2] : SSet.{u}) ⟶ C) :
    (IsSEquivalence S (stdSimplex.δ 2 ≫ σ) → IsSEquivalence S (stdSimplex.δ 0 ≫ σ) →
      IsSEquivalence S (stdSimplex.δ 1 ≫ σ)) ∧
    (IsSEquivalence S (stdSimplex.δ 2 ≫ σ) → IsSEquivalence S (stdSimplex.δ 1 ≫ σ) →
      IsSEquivalence S (stdSimplex.δ 0 ≫ σ)) ∧
    (IsSEquivalence S (stdSimplex.δ 0 ≫ σ) → IsSEquivalence S (stdSimplex.δ 1 ≫ σ) →
      IsSEquivalence S (stdSimplex.δ 2 ≫ σ)) :=
  ⟨fun h₂ h₀ z hz ↦ (twoOfThree_representedEdge z σ).1 (h₂ z hz) (h₀ z hz),
   fun h₂ h₁ z hz ↦ (twoOfThree_representedEdge z σ).2.1 (h₂ z hz) (h₁ z hz),
   fun h₀ h₁ z hz ↦ (twoOfThree_representedEdge z σ).2.2 (h₀ z hz) (h₁ z hz)⟩

private theorem arrowEndpoint_arrowVertex (g : (Δ[1] : SSet.{u}) ⟶ C) (i : Fin 2) :
    (arrowEndpoint C i).app (op ⦋0⦌) (arrowVertex g) =
      g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) := by
  change (SSet.const (X := (Δ[0] : SSet.{u})) (arrowVertex g) ≫ arrowEndpoint C i).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) = _
  rw [← SSet.yonedaEquiv_symm_zero, arrowVertex, Equiv.symm_apply_apply, curry_arrowEndpoint]
  change (leftCylinderEndpoint i (Δ[0] : SSet.{u}) ≫ fst _ _ ≫ g).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) = _
  rw [← Category.assoc, leftCylinderEndpoint, lift_fst, SSet.const_comp]
  change SSet.yonedaEquiv (SSet.const _) = _
  exact SSet.yonedaEquiv_const _

private def arrowEndpointEdge {g₀ g₁ : (Δ[1] : SSet.{u}) ⟶ C}
    (u : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (h₀ : edgeSource u = arrowVertex g₀) (h₁ : edgeTarget u = arrowVertex g₁) (i : Fin 2) :
    C.Edge (g₀.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))
      (g₁.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) :=
  SSet.Edge.mk (SSet.yonedaEquiv (u ≫ arrowEndpoint C i))
    (by
      rw [← edgeSource_eq_d1]
      change (arrowEndpoint C i).app (op ⦋0⦌) (edgeSource u) = _
      rw [h₀]
      exact arrowEndpoint_arrowVertex g₀ i)
    (by
      rw [← edgeTarget_eq_d0]
      change (arrowEndpoint C i).app (op ⦋0⦌) (edgeTarget u) = _
      rw [h₁]
      exact arrowEndpoint_arrowVertex g₁ i)

/-- Helper: given an arrow in `Fun(Δ¹, C)` from `g₀` to `g₁`, its source and target endpoint edges
form a commutative square with `g₀` and `g₁` in the enriched homotopy category. -/
private theorem arrowSquare_comm_eEdge [C.Quasicategory]
    {g₀ g₁ : (Δ[1] : SSet.{u}) ⟶ C}
    (u : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (h₀ : edgeSource u = arrowVertex g₀) (h₁ : edgeTarget u = arrowVertex g₁) :
    eEdge (edgeOfSimplicialMap g₀) ≫ eEdge (arrowEndpointEdge u h₀ h₁ 1) =
      eEdge (arrowEndpointEdge u h₀ h₁ 0) ≫ eEdge (edgeOfSimplicialMap g₁) := by
  let cyl : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ C := MonoidalClosed.uncurry u
  have hcyl₀ : SSet.ι₀ ≫ cyl = g₀ := by
    have h1 : SSet.ι₀ =
        CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
          (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
          ((Δ[1] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 2)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₀]
      · apply SSet.yonedaEquiv.injective
        apply stdSimplex.ext
        intro i
        fin_cases i <;> rfl
    rw [h1, Category.assoc, show ((Δ[1] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 2)) ≫ cyl =
        MonoidalClosed.uncurry (stdSimplex.δ (1 : Fin 2) ≫ u) from
      (MonoidalClosed.uncurry_natural_left _ _).symm, delta_one_comp_eq_const_edgeSource, h₀,
      ← SSet.yonedaEquiv_symm_zero]
    exact edgeOfArrowVertex_arrowVertex g₀
  have hcyl₁ : SSet.ι₁ ≫ cyl = g₁ := by
    have h1 : SSet.ι₁ =
        CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
          (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
          ((Δ[1] : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 2)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₁]
      · apply SSet.yonedaEquiv.injective
        apply stdSimplex.ext
        intro i
        fin_cases i <;> rfl
    rw [h1, Category.assoc, show ((Δ[1] : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 2)) ≫ cyl =
        MonoidalClosed.uncurry (stdSimplex.δ (0 : Fin 2) ≫ u) from
      (MonoidalClosed.uncurry_natural_left _ _).symm, delta_zero_comp_eq_const_edgeTarget, h₁,
      ← SSet.yonedaEquiv_symm_zero]
    exact edgeOfArrowVertex_arrowVertex g₁
  let T : SSet.Homotopy g₀ g₁ := simplicialHomotopyOfCylinder cyl hcyl₀ hcyl₁
  let idEdge : (Δ[1] : SSet.{u}).Edge (stdSimplex.obj₀Equiv.symm 0)
      (stdSimplex.obj₀Equiv.symm 1) :=
    SSet.Edge.mk (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
      (by
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, Category.comp_id]
        apply stdSimplex.ext; intro i; fin_cases i; rfl)
      (by
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, Category.comp_id]
        apply stdSimplex.ext; intro i; fin_cases i; rfl)
  have hcomp := (eEdge_comp (Edge.CompStruct.ofSimplicialObjectHomotopy T.toSimplicialObjectHomotopy
      idEdge)).trans
    (eEdge_comp (Edge.CompStruct.ofSimplicialObjectHomotopy' T.toSimplicialObjectHomotopy
      idEdge)).symm
  have he₀ : idEdge.map g₀ = edgeOfSimplicialMap g₀ := by
    apply Edge.ext
    change g₀.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 Δ[1])) = SSet.yonedaEquiv g₀
    rw [← SSet.yonedaEquiv_comp, Category.id_comp]
  have he₁ : idEdge.map g₁ = edgeOfSimplicialMap g₁ := by
    apply Edge.ext
    change g₁.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 Δ[1])) = SSet.yonedaEquiv g₁
    rw [← SSet.yonedaEquiv_comp, Category.id_comp]
  have hEnd (i : Fin 2) :
      Edge.ofSimplicialObjectHomotopy T.toSimplicialObjectHomotopy
        (stdSimplex.obj₀Equiv.symm i) = arrowEndpointEdge u h₀ h₁ i := by
    apply Edge.ext
    apply SSet.yonedaEquiv.symm.injective
    rw [simplicialHomotopy_component_yoneda]
    change leftCylinderEndpoint i (Δ[1] : SSet.{u}) ≫ cyl =
      SSet.yonedaEquiv.symm (SSet.yonedaEquiv (u ≫ arrowEndpoint C i))
    rw [Equiv.symm_apply_apply, ← curry_arrowEndpoint, MonoidalClosed.curry_uncurry]
  simpa only [he₀, he₁, hEnd 0, hEnd 1] using hcomp

/-- **Retract stability** of `S`-equivalences in the homotopy category of the arrow quasicategory
`h(Fun(Δ¹, C))` (with no colimit assumptions on `C`). -/
theorem IsSEquivalence.of_isEdgeRetract [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} {f' f : (Δ[1] : SSet.{u}) ⟶ C}
    (h : IsEdgeRetract f' f) (hf : IsSEquivalence S f) : IsSEquivalence S f' := by
  obtain ⟨σ, h0, h1, h2, hlong⟩ := (isEdgeRetract_iff_exists_simplex (f' := f') (f := f)).1 h
  let uI := stdSimplex.δ (2 : Fin 3) ≫ σ
  let uR := stdSimplex.δ (0 : Fin 3) ≫ σ
  have hr_src : edgeSource uR = arrowVertex f := by
    have hδ10 : stdSimplex.δ.{u} (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
      simpa only [CosimplicialObject.δ, Functor.map_comp] using
        congrArg stdSimplex.{u}.map (by decide :
          SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) =
            SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3))
    apply SSet.yonedaEquiv.symm.injective
    rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero,
      ← delta_one_comp_eq_const_edgeSource, ← Category.assoc, hδ10, Category.assoc,
      delta_zero_comp_eq_const_edgeTarget, h1]
  have hsqI := arrowSquare_comm_eEdge uI h0 h1
  have hsqR := arrowSquare_comm_eEdge uR hr_src h2
  let aI := arrowEndpointEdge uI h0 h1 0
  let bI := arrowEndpointEdge uI h0 h1 1
  let aR := arrowEndpointEdge uR hr_src h2 0
  let bR := arrowEndpointEdge uR hr_src h2 1
  have hret (i : Fin 2) :
      eEdge (arrowEndpointEdge uI h0 h1 i) ≫ eEdge (arrowEndpointEdge uR hr_src h2 i) =
        𝟙 (eVertex C (f'.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))) := by
    let t : SSet.Edge.CompStruct (arrowEndpointEdge uI h0 h1 i) (arrowEndpointEdge uR hr_src h2 i)
        (SSet.Edge.id (f'.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))) :=
      SSet.Edge.CompStruct.mk (SSet.yonedaEquiv (σ ≫ arrowEndpoint C i))
        (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]; rfl)
        (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]; rfl)
        (by
          rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hlong, Category.assoc,
            SSet.const_comp, arrowEndpoint_arrowVertex f' i, yonedaEquiv_deg_const]
          rfl)
    rw [eEdge_comp t, eEdge_eq, SSet.HomotopyCategory.homMk_id, CategoryTheory.Functor.map_id,
      Category.id_comp, eqToHom_trans, eqToHom_refl]
  intro z hz
  have hfz : IsIso (preHom (eEdge (edgeOfSimplicialMap f)) (eVertex C z)) :=
    (isEquivalenceEdge_representedEdge_iff_eEdge z f).1 (hf z hz)
  rw [isEquivalenceEdge_representedEdge_iff_eEdge]
  have h1' : preHom (eEdge bI) (eVertex C z) ≫ preHom (eEdge (edgeOfSimplicialMap f')) (eVertex C z) =
      preHom (eEdge (edgeOfSimplicialMap f)) (eVertex C z) ≫ preHom (eEdge aI) (eVertex C z) := by
    rw [← eHomWhiskerRight_comp, ← eHomWhiskerRight_comp]
    exact congrArg (preHom · (eVertex C z)) hsqI
  have h2' : preHom (eEdge bR) (eVertex C z) ≫ preHom (eEdge (edgeOfSimplicialMap f)) (eVertex C z) =
      preHom (eEdge (edgeOfSimplicialMap f')) (eVertex C z) ≫ preHom (eEdge aR) (eVertex C z) := by
    rw [← eHomWhiskerRight_comp, ← eHomWhiskerRight_comp]
    exact congrArg (preHom · (eVertex C z)) hsqR
  have hr₀ : preHom (eEdge aR) (eVertex C z) ≫ preHom (eEdge aI) (eVertex C z) = 𝟙 _ := by
    rw [← eHomWhiskerRight_comp, hret 0, eHomWhiskerRight_id]
  have hr₁ : preHom (eEdge bR) (eVertex C z) ≫ preHom (eEdge bI) (eVertex C z) = 𝟙 _ := by
    rw [← eHomWhiskerRight_comp, hret 1, eHomWhiskerRight_id]
  refine ⟨⟨preHom (eEdge aR) (eVertex C z) ≫
      inv (preHom (eEdge (edgeOfSimplicialMap f)) (eVertex C z)) ≫
      preHom (eEdge bI) (eVertex C z), ?_, ?_⟩⟩
  · rw [← Category.assoc, ← h2', Category.assoc, IsIso.hom_inv_id_assoc, hr₁]
  · rw [Category.assoc, Category.assoc, h1', ← Category.assoc (inv _), IsIso.inv_hom_id,
      Category.id_comp, hr₀]

/-- Two homotopic morphisms with the same endpoints are `S`-equivalences together. -/
theorem isSEquivalence_iff_of_homMk_eq [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} {x y : C _⦋0⦌} {f g : SSet.Edge x y}
    (h : SSet.HomotopyCategory.homMk f = SSet.HomotopyCategory.homMk g) :
    IsSEquivalence S (SSet.yonedaEquiv.symm f.edge) ↔
      IsSEquivalence S (SSet.yonedaEquiv.symm g.edge) := by
  have heq (z : C _⦋0⦌) :
      IsEquivalenceEdge (representedEdge z (SSet.yonedaEquiv.symm f.edge)) ↔
        IsEquivalenceEdge (representedEdge z (SSet.yonedaEquiv.symm g.edge)) := by
    rw [isEquivalenceEdge_representedEdge_iff_eEdge, isEquivalenceEdge_representedEdge_iff_eEdge,
      isIso_eHomWhiskerRight_edge_iff (edgeOfSimplicialMap _) f (Equiv.apply_symm_apply _ _) z,
      isIso_eHomWhiskerRight_edge_iff (edgeOfSimplicialMap _) g (Equiv.apply_symm_apply _ _) z]
    have he : eEdge f = eEdge g := by
      rw [eEdge_eq f, eEdge_eq g, h]
    rw [he]
  exact forall₂_congr fun z _ ↦ heq z

/-! ### Detection on `S`-local objects (Yoneda in `hC`) -/

/-- **Yoneda detection on `S`-local objects**: an `S`-equivalence between two `S`-local objects
is an equivalence in `C`. -/
theorem isEquivalenceEdge_of_isSEquivalence [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} {f : (Δ[1] : SSet.{u}) ⟶ C}
    (hf : IsSEquivalence S f)
    (hs : IsSLocalObject S (edgeSource f)) (ht : IsSLocalObject S (edgeTarget f)) :
    IsEquivalenceEdge f := by
  have h1 : IsIso (preHom (eEdge (edgeOfSimplicialMap f)) (eVertex C (edgeSource f))) :=
    (isEquivalenceEdge_representedEdge_iff_eEdge (edgeSource f) f).1 (hf _ hs)
  have h2 : IsIso (preHom (eEdge (edgeOfSimplicialMap f)) (eVertex C (edgeTarget f))) :=
    (isEquivalenceEdge_representedEdge_iff_eEdge (edgeTarget f) f).1 (hf _ ht)
  have hIso : IsIso (eEdge (edgeOfSimplicialMap f)) := isIso_of_preHom (eEdge (edgeOfSimplicialMap f))
  exact isIso_homMk_of_edge_eq (edgeOfSimplicialMap f) (Edge.mk' (SSet.yonedaEquiv f)) rfl
    ((isIso_eEdge_iff _).1 hIso)

/-- Between two `S`-local objects, being an `S`-equivalence is equivalent to being an equivalence
in `C`. -/
theorem isSEquivalence_iff_isEquivalenceEdge_of_isSLocalObject [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} {f : (Δ[1] : SSet.{u}) ⟶ C}
    (hs : IsSLocalObject S (edgeSource f)) (ht : IsSLocalObject S (edgeTarget f)) :
    IsSEquivalence S f ↔ IsEquivalenceEdge f :=
  ⟨fun hf ↦ isEquivalenceEdge_of_isSEquivalence hf hs ht,
    isSEquivalence_of_isEquivalenceEdge S⟩

/-! ### Monotonicity and Galois connection -/

/-- Enlarging `S` shrinks the class of `S`-local objects. -/
theorem IsSLocalObject.anti {S T : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hST : S ⊆ T)
    {z : C _⦋0⦌} (hz : IsSLocalObject T z) : IsSLocalObject S z :=
  fun s hs ↦ hz s (hST hs)

/-- Antitonicity of the set of `S`-local objects in `S`. -/
theorem localObjects_anti {S T : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hST : S ⊆ T) :
    {z | IsSLocalObject T z} ⊆ {z | IsSLocalObject S z} :=
  fun _ hz ↦ IsSLocalObject.anti hST hz

/-- Enlarging `S` enlarges the class of `S`-equivalences. -/
theorem IsSEquivalence.mono {S T : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hST : S ⊆ T)
    {f : (Δ[1] : SSet.{u}) ⟶ C} (hf : IsSEquivalence S f) : IsSEquivalence T f :=
  fun z hz ↦ hf z (IsSLocalObject.anti hST hz)

/-- Monotonicity of the set of `S`-equivalences in `S`. -/
theorem sEquivalences_mono {S T : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hST : S ⊆ T) :
    {f | IsSEquivalence S f} ⊆ {f | IsSEquivalence T f} :=
  fun _ hf ↦ IsSEquivalence.mono hST hf

/-- Replacing `S` by the full class of `S`-equivalences does not change the `S`-local objects. -/
theorem isSLocalObject_sEquivalences_iff (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) (z : C _⦋0⦌) :
    IsSLocalObject {f | IsSEquivalence S f} z ↔ IsSLocalObject S z :=
  ⟨fun h s hs ↦ h s (isSEquivalence_of_mem hs), fun hz _ hf ↦ hf z hz⟩

/-- `Local(SEquiv(S)) = Local(S)`. -/
theorem localObjects_sEquivalences (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) :
    {z | IsSLocalObject {f | IsSEquivalence S f} z} = {z | IsSLocalObject S z} :=
  Set.ext (isSLocalObject_sEquivalences_iff S)

/-- Idempotence: the `SEquiv(S)`-equivalences are precisely the `S`-equivalences. -/
theorem isSEquivalence_sEquivalences_iff (S : Set ((Δ[1] : SSet.{u}) ⟶ C))
    (f : (Δ[1] : SSet.{u}) ⟶ C) :
    IsSEquivalence {g | IsSEquivalence S g} f ↔ IsSEquivalence S f :=
  forall_congr' fun z ↦ imp_congr_left (isSLocalObject_sEquivalences_iff S z)

/-- The antitone–antitone Galois connection between sets of morphisms of `C` and sets of objects
of `C` induced by the locality relation. Its closure operator sends `S` to
`{f | IsSEquivalence S f}`. -/
theorem galoisConnection_localObjects (C : SSet.{u}) :
    GaloisConnection
      (fun S : Set ((Δ[1] : SSet.{u}) ⟶ C) ↦ OrderDual.toDual {z : C _⦋0⦌ | IsSLocalObject S z})
      (fun Z : (Set (C _⦋0⦌))ᵒᵈ ↦
        {f | ∀ z ∈ OrderDual.ofDual Z, IsEquivalenceEdge (representedEdge z f)}) :=
  fun _ _ ↦ ⟨fun h _ hf _ hz ↦ h hz _ hf, fun h _ hz _ hf ↦ h hf _ hz⟩

end

end HigherToposTheory
