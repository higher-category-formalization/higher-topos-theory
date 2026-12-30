module

public import HigherToposTheory.Chapter4.FullVertexImageFunctor
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
public import HigherToposTheory.Chapter5.PresheafRecognition
public import HigherToposTheory.Chapter6.ConnectivityInvariance
public import HigherToposTheory.Chapter6.HypercompletionWhitehead
public import HigherToposTheory.Chapter6.InitialSheaves

import HigherToposTheory.Chapter5.ArrowsInvertedByObjects

import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences

/-!
# The hypercompletion as a localization of presheaves

[HTT Proposition 6.5.2.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=688), printed
pp. 670–671. The proof in the source compares the ∞-category `N(A°)` of the local model
structure on simplicial presheaves with `Shv(C)^∧` through an equivalence `θ : N(A'°) ⟶ P(C)`.
This file proves the ∞-categorical part of that argument in an arbitrary quasicategory
(`exists_categoricalEquivalence_hypercompletion`).

Let `θ : X ⟶ P` be a categorical equivalence, `Shv ⊆ P` the full subcategory of objects local
for a class `T`, and `S` a class of edges of `X`. If every arrow of `T` is isomorphic to the image
of an arrow of `S` (the covering sieves of the source are local equivalences), if the arrows of
`S` between objects over `Shv` are exactly those whose images are `∞`-connective in `Shv` (local
equivalences are detected by homotopy sheaves), and if locality for `S` of an object over `Shv`
may be tested on those arrows, then `θ` restricts to an equivalence from the `S`-local objects
of `X` onto `Shv^∧`.

The supporting lemmas show that locality is transported along fully faithful maps and only
depends on arrows and objects up to isomorphism in the homotopy category.
-/

@[expose] public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

namespace HypercompletePresentation

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "preHom" => eHomWhiskerRight H

open LocalEquivalences

set_option backward.isDefEq.respectTransparency false in
private theorem isEquivalenceEdge_representedEdge_iff {C : SSet.{u}} [C.Quasicategory]
    {a b : C _⦋0⦌} (e : Edge a b) (z : C _⦋0⦌) :
    IsEquivalenceEdge (representedEdge z (SSet.yonedaEquiv.symm e.edge)) ↔
      IsIso (preHom (eEdge e) (eVertex C z)) := by
  let f := SSet.yonedaEquiv.symm e.edge
  have step {a' b' : C _⦋0⦌} (e' : Edge a' b')
      (ha : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = a')
      (hb : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = b')
      (he' : (edgeOfSimplicialMap f).edge = e'.edge) :
      IsEquivalenceEdge (representedEdge z f) ↔ IsIso (preHom (eEdge e') (eVertex C z)) := by
    subst a' b'
    rw [← Edge.ext he']
    unfold eEdge
    rw [homotopyEnrichmentEdge_raw, ← isIso_nativePrecomposition_iff_representedEdge]
    exact isIso_nativePrecomposition_iff_isIso_eHomWhiskerRight z f
  exact step e (edgeMap_source e) (edgeMap_target e) (Equiv.apply_symm_apply _ _)

/-- The edge of a simplicial map `Δ[1] ⟶ C`. -/
private abbrev edgeOf {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :=
  Edge.mk' (SSet.yonedaEquiv f)

private theorem yonedaEquiv_symm_edgeOf {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    SSet.yonedaEquiv.symm (edgeOf f).edge = f :=
  Equiv.symm_apply_apply _ _

private theorem isEquivalenceEdge_representedEdge_iff' {C : SSet.{u}} [C.Quasicategory]
    (f : (Δ[1] : SSet.{u}) ⟶ C) (z : C _⦋0⦌) :
    IsEquivalenceEdge (representedEdge z f) ↔ IsIso (preHom (eEdge (edgeOf f)) (eVertex C z)) := by
  have h := isEquivalenceEdge_representedEdge_iff (edgeOf f) z
  rwa [yonedaEquiv_symm_edgeOf] at h

/-- Locality is transported along a fully faithful map. -/
private theorem isIso_preHom_map_iff {X P : SSet.{u}} {θ : X ⟶ P}
    (hθ : SimplicialMap.IsFullyFaithful θ) {a b : X _⦋0⦌} (e : Edge a b) (z : X _⦋0⦌) :
    IsIso (preHom (eEdge e) (eVertex X z)) ↔
      IsIso (preHom (eEdge (e.map θ)) (eVertex P (θ.app (op ⦋0⦌) z))) := by
  have h := preHom_map θ e z
  have ha : IsIso (homotopyHomMap θ (x := a) (y := z) rfl rfl) := isIso_hMap_of_fullyFaithful θ hθ a z
  have hb : IsIso (homotopyHomMap θ (x := b) (y := z) rfl rfl) := isIso_hMap_of_fullyFaithful θ hθ b z
  constructor
  · intro h₁
    have h₂ : IsIso (preHom (eEdge e) (eVertex X z) ≫
        homotopyHomMap θ (x := a) (y := z) rfl rfl) := @IsIso.comp_isIso _ _ _ _ _ _ _ h₁ ha
    rw [h] at h₂
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ hb h₂
  · intro h₁
    have h₂ : IsIso (homotopyHomMap θ (x := b) (y := z) rfl rfl ≫
        preHom (eEdge (e.map θ)) (eVertex P (θ.app (op ⦋0⦌) z))) :=
      @IsIso.comp_isIso _ _ _ _ _ _ _ hb h₁
    rw [← h] at h₂
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ ha h₂

/-- **Locality along a fully faithful map.** An object `z` is local for an edge `f` exactly when
its image is local for the image of `f`. -/
theorem isEquivalenceEdge_representedEdge_comp_iff {X P : SSet.{u}} [X.Quasicategory]
    [P.Quasicategory] {θ : X ⟶ P} (hθ : SimplicialMap.IsFullyFaithful θ)
    (f : (Δ[1] : SSet.{u}) ⟶ X) (z : X _⦋0⦌) :
    IsEquivalenceEdge (representedEdge z f) ↔
      IsEquivalenceEdge (representedEdge (θ.app (op ⦋0⦌) z) (f ≫ θ)) := by
  rw [isEquivalenceEdge_representedEdge_iff', isIso_preHom_map_iff hθ]
  have h := isEquivalenceEdge_representedEdge_iff ((edgeOf f).map θ) (θ.app (op ⦋0⦌) z)
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, yonedaEquiv_symm_edgeOf] at h
  exact h.symm

private theorem isIso_preHom_conj_iff {E : Type*} [EnrichedCategory H E]
    {a a' b b' : ForgetEnrichment H E} (α : a' ⟶ a) (φ : a ⟶ b) (β : b ⟶ b') [IsIso α] [IsIso β]
    (z : ForgetEnrichment H E) :
    IsIso (preHom (α ≫ φ ≫ β) z) ↔ IsIso (preHom φ z) := by
  have := isIso_preHom α z
  have := isIso_preHom β z
  rw [eHomWhiskerRight_comp, eHomWhiskerRight_comp, isIso_comp_right_iff, isIso_comp_left_iff]

private theorem isIso_preHom_eEdge_iff {C : SSet.{u}} [C.Quasicategory] {a b : C _⦋0⦌}
    (e : Edge a b) (z : C _⦋0⦌) :
    IsIso (preHom (eEdge e) (eVertex C z)) ↔
      IsIso (preHom ((hoToForgetEnrichment C).map (HomotopyCategory.homMk e)) (eVertex C z)) := by
  rw [eEdge_eq e]
  exact isIso_preHom_conj_iff _ _ _ _

/-- **Locality only depends on the arrow up to isomorphism in the homotopy category.** -/
theorem isEquivalenceEdge_representedEdge_iff_of_commSq {C : SSet.{u}} [C.Quasicategory]
    {x y x' y' : C _⦋0⦌} (e : Edge x y) (e' : Edge x' y')
    (i : HomotopyCategory.mk x ≅ HomotopyCategory.mk x')
    (j : HomotopyCategory.mk y ≅ HomotopyCategory.mk y')
    (w : HomotopyCategory.homMk e ≫ j.hom = i.hom ≫ HomotopyCategory.homMk e') (z : C _⦋0⦌) :
    IsEquivalenceEdge (representedEdge z (SSet.yonedaEquiv.symm e.edge)) ↔
      IsEquivalenceEdge (representedEdge z (SSet.yonedaEquiv.symm e'.edge)) := by
  rw [isEquivalenceEdge_representedEdge_iff, isEquivalenceEdge_representedEdge_iff,
    isIso_preHom_eEdge_iff, isIso_preHom_eEdge_iff]
  let F := hoToForgetEnrichment C
  have hw := congrArg (fun k ↦ preHom (F.map k) (eVertex C z)) w
  simp only [Functor.map_comp, eHomWhiskerRight_comp] at hw
  have := isIso_preHom (F.map i.hom) (eVertex C z)
  have := isIso_preHom (F.map j.hom) (eVertex C z)
  constructor
  · intro h
    have : IsIso (preHom (F.map (HomotopyCategory.homMk e')) (eVertex C z) ≫
        preHom (F.map i.hom) (eVertex C z)) := by rw [← hw]; infer_instance
    exact IsIso.of_isIso_comp_right _ (preHom (F.map i.hom) (eVertex C z))
  · intro h
    have : IsIso (preHom (F.map j.hom) (eVertex C z) ≫
        preHom (F.map (HomotopyCategory.homMk e)) (eVertex C z)) := by rw [hw]; infer_instance
    exact IsIso.of_isIso_comp_left (preHom (F.map j.hom) (eVertex C z)) _

/-- **Locality is invariant under equivalence of objects.** -/
theorem isEquivalenceEdge_representedEdge_iff_of_iso {C : SSet.{u}} [C.Quasicategory]
    {z z' : C _⦋0⦌} (i : HomotopyCategory.mk z ≅ HomotopyCategory.mk z')
    (f : (Δ[1] : SSet.{u}) ⟶ C) :
    IsEquivalenceEdge (representedEdge z f) ↔ IsEquivalenceEdge (representedEdge z' f) := by
  rw [isEquivalenceEdge_representedEdge_iff', isEquivalenceEdge_representedEdge_iff']
  exact ⟨fun _ ↦ isIso_preHom_of_targetIso _ (enrichedVertexIso i),
    fun _ ↦ isIso_preHom_of_targetIso _ (enrichedVertexIso i.symm)⟩

/-! ### Arrows of the homotopy category given by maps `Δ[1] ⟶ C` -/

local notation "iv" => SSet.stdSimplex.obj₀Equiv.symm

/-- The edge of a map `Δ[1] ⟶ C`, between the images of the two vertices of `Δ[1]`. -/
def vertexEdge {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    C.Edge (f.app (op ⦋0⦌) (iv 0)) (f.app (op ⦋0⦌) (iv 1)) :=
  SSet.Edge.mk (SSet.yonedaEquiv f)
    (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp, stdSimplex.δ_one_eq_const,
      SSet.yonedaEquiv_const])
    (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp, stdSimplex.δ_zero_eq_const,
      SSet.yonedaEquiv_const])

/-- The arrow of the homotopy category represented by a map `Δ[1] ⟶ C`. -/
def arrowOf {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) : Arrow C.HomotopyCategory :=
  Arrow.mk (HomotopyCategory.homMk (vertexEdge f))

theorem yonedaEquiv_symm_vertexEdge {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    SSet.yonedaEquiv.symm (vertexEdge f).edge = f :=
  Equiv.symm_apply_apply _ _

theorem vertexEdge_comp {C D : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) (g : C ⟶ D) :
    vertexEdge (f ≫ g) = (vertexEdge f).map g :=
  Edge.ext (by rw [Edge.map_edge]; rfl)

theorem arrowOf_comp {C D : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) (g : C ⟶ D) :
    arrowOf (f ≫ g) = (mapHomotopyCategory g).mapArrow.obj (arrowOf f) := by
  simp only [arrowOf, vertexEdge_comp, Functor.mapArrow_obj, Arrow.mk_hom,
    mapHomotopyCategory_map_homMk]
  rfl

/-- Locality only depends on the isomorphism class of the represented arrow. -/
theorem isEquivalenceEdge_representedEdge_iff_of_arrowIso {C : SSet.{u}} [C.Quasicategory]
    {f g : (Δ[1] : SSet.{u}) ⟶ C} (e : arrowOf f ≅ arrowOf g) (z : C _⦋0⦌) :
    IsEquivalenceEdge (representedEdge z f) ↔ IsEquivalenceEdge (representedEdge z g) := by
  have h := isEquivalenceEdge_representedEdge_iff_of_commSq (vertexEdge f) (vertexEdge g)
    (Arrow.leftFunc.mapIso e) (Arrow.rightFunc.mapIso e) e.hom.w.symm z
  rwa [yonedaEquiv_symm_vertexEdge, yonedaEquiv_symm_vertexEdge] at h

private theorem isNConnective_vertexEdge_iff (C : SSet.{u}) (f : (Δ[1] : SSet.{u}) ⟶ C)
    (n : WithBot (WithTop ℕ)) :
    IsNConnective n (Edge.mk' (SSet.yonedaEquiv f)) ↔ IsNConnective n (vertexEdge f) := by
  have h0 : C.δ 1 (SSet.yonedaEquiv f) = f.app (op ⦋0⦌) (iv 0) := (vertexEdge f).src_eq
  have h1 : C.δ 0 (SSet.yonedaEquiv f) = f.app (op ⦋0⦌) (iv 1) := (vertexEdge f).tgt_eq
  have key : ∀ {a b : C _⦋0⦌} (e : Edge a b) (ha : a = f.app (op ⦋0⦌) (iv 0))
      (hb : b = f.app (op ⦋0⦌) (iv 1)), e.edge = SSet.yonedaEquiv f →
      (IsNConnective n e ↔ IsNConnective n (vertexEdge f)) := by
    intro a b e ha hb he
    subst ha hb
    rw [Edge.ext (e := e) (e' := vertexEdge f) he]
  exact key _ h0 h1 rfl

/-- Infinite connectivity only depends on the isomorphism class of the represented arrow. -/
theorem mem_infinityConnectiveEdges_iff_of_arrowIso {C : SSet.{u}} [C.Quasicategory]
    {f g : (Δ[1] : SSet.{u}) ⟶ C} (e : arrowOf f ≅ arrowOf g) :
    f ∈ infinityConnectiveEdges C ↔ g ∈ infinityConnectiveEdges C := by
  change IsNConnective ⊤ (Edge.mk' (SSet.yonedaEquiv f)) ↔
    IsNConnective ⊤ (Edge.mk' (SSet.yonedaEquiv g))
  rw [isNConnective_vertexEdge_iff, isNConnective_vertexEdge_iff]
  exact isNConnective_iff_of_commSq (Arrow.leftFunc.mapIso e) (Arrow.rightFunc.mapIso e)
    e.hom.w.symm ⊤

/-- Locality, unfolded. -/
theorem isLocal_iff {C : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) (z : C _⦋0⦌) :
    IsLocal S z ↔ ∀ f ∈ S, IsEquivalenceEdge (representedEdge z f) :=
  Iff.rfl

/-- Every object is local for the empty class. -/
theorem isLocal_empty {C : SSet.{u}} (z : C _⦋0⦌) :
    IsLocal (∅ : Set ((Δ[1] : SSet.{u}) ⟶ C)) z :=
  fun _ hf ↦ absurd hf (Set.notMem_empty _)

/-- Local objects form a replete class. -/
theorem isLocal_of_iso {C : SSet.{u}} [C.Quasicategory] {T : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    {z z' : C _⦋0⦌} (i : HomotopyCategory.mk z ≅ HomotopyCategory.mk z') (hz : IsLocal T z) :
    IsLocal T z' :=
  fun f hf ↦ (isEquivalenceEdge_representedEdge_iff_of_iso i f).1 (hz f hf)

/-- Fully faithful maps reflect isomorphisms of objects of the homotopy category. -/
theorem nonempty_iso_of_isFullyFaithful {Y Z : SSet.{u}} {i : Y ⟶ Z}
    (hi : SimplicialMap.IsFullyFaithful i) {y y' : Y _⦋0⦌}
    (e : HomotopyCategory.mk (i.app (op ⦋0⦌) y) ≅ HomotopyCategory.mk (i.app (op ⦋0⦌) y')) :
    Nonempty (HomotopyCategory.mk y ≅ HomotopyCategory.mk y') :=
  ⟨hi.ordinary.some.preimageIso e⟩


/-- Fully faithful maps reflect isomorphisms of represented arrows. -/
theorem nonempty_arrowIso_of_isFullyFaithful {Y Z : SSet.{u}} {i : Y ⟶ Z}
    (hi : SimplicialMap.IsFullyFaithful i) {f g : (Δ[1] : SSet.{u}) ⟶ Y}
    (e : arrowOf (f ≫ i) ≅ arrowOf (g ≫ i)) : Nonempty (arrowOf f ≅ arrowOf g) := by
  let F := mapHomotopyCategory i
  let ff := hi.ordinary.some
  let e' : F.mapArrow.obj (arrowOf f) ≅ F.mapArrow.obj (arrowOf g) :=
    eqToIso (arrowOf_comp f i).symm ≪≫ e ≪≫ eqToIso (arrowOf_comp g i)
  refine ⟨Arrow.isoMk (ff.preimageIso (Arrow.leftFunc.mapIso e'))
    (ff.preimageIso (Arrow.rightFunc.mapIso e')) (ff.map_injective ?_)⟩
  have hw := e'.hom.w
  simp only [Functor.map_comp, Functor.FullyFaithful.preimageIso_hom, Functor.FullyFaithful.map_preimage]
  exact hw

/-- The arrow of the edge of an arbitrary edge. -/
theorem arrowOf_yonedaEquiv_symm {C : SSet.{u}} {a b : C _⦋0⦌} (e : Edge a b) :
    Nonempty (arrowOf (SSet.yonedaEquiv.symm e.edge) ≅ Arrow.mk (HomotopyCategory.homMk e)) := by
  have key : ∀ {a' b' : C _⦋0⦌} (e' : Edge a' b') (ha : a' = a) (hb : b' = b),
      e'.edge = e.edge → Nonempty (Arrow.mk (HomotopyCategory.homMk e') ≅
        Arrow.mk (HomotopyCategory.homMk e)) := by
    intro a' b' e' ha hb he
    subst ha hb
    rw [Edge.ext he]
    exact ⟨Iso.refl _⟩
  exact key (vertexEdge (SSet.yonedaEquiv.symm e.edge)) (edgeMap_source e) (edgeMap_target e)
    (Equiv.apply_symm_apply _ _)

/-- A map whose composite with a fully faithful map is fully faithful is fully faithful. -/
theorem isFullyFaithful_of_comp {Y Z W : SSet.{u}} {f : Y ⟶ Z} {i : Z ⟶ W}
    (hi : SimplicialMap.IsFullyFaithful i) (h : SimplicialMap.IsFullyFaithful (f ≫ i)) :
    SimplicialMap.IsFullyFaithful f := by
  rw [SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory] at h hi ⊢
  intro x y
  have h₁ : IsIso (homotopyHomMap i (x := f.app (op ⦋0⦌) x) (y := f.app (op ⦋0⦌) y) rfl rfl) :=
    hi (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)
  have hcomp : IsIso (homotopyHomMap f (x := x) (y := y) rfl rfl ≫
      homotopyHomMap i (x := f.app (op ⦋0⦌) x) (y := f.app (op ⦋0⦌) y) rfl rfl) := by
    rw [homotopyHomMap_comp f i _ rfl (x := x) (y := y) rfl rfl rfl rfl rfl rfl]
    exact h x y
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ h₁ hcomp

/-- The two vertices of `Δ[1]`. -/
private theorem forall_vertex_interval {P : (Δ[1] : SSet.{u}) _⦋0⦌ → Prop} (h0 : P (iv 0))
    (h1 : P (iv 1)) (v : (Δ[1] : SSet.{u}) _⦋0⦌) : P v := by
  obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  fin_cases k
  · exact h0
  · exact h1

/-! ### The abstract form of the argument -/

variable {X P : SSet.{u}} [X.Quasicategory] [P.Quasicategory]

/-- The objects of `P` which are local for the class `T`. -/
abbrev localObjects (T : Set ((Δ[1] : SSet.{u}) ⟶ P)) : ObjectProperty P.HomotopyCategory :=
  fun z ↦ IsLocal T (HomotopyCategory.objEquiv z)

/-- The full subcategory of `P` on the objects which are local for `T`. -/
abbrev localSubcategory (T : Set ((Δ[1] : SSet.{u}) ⟶ P)) : P.Subcomplex :=
  fullSubcategory P (localObjects T)

omit [P.Quasicategory] in
theorem mem_localSubcategory_iff (T : Set ((Δ[1] : SSet.{u}) ⟶ P)) (z : P _⦋0⦌) :
    z ∈ (localSubcategory T).obj (op ⦋0⦌) ↔ IsLocal T z :=
  mem_fullSubcategory_obj_zero _ z

section Main

variable (θ : X ⟶ P) (T : Set ((Δ[1] : SSet.{u}) ⟶ P)) (S : Set ((Δ[1] : SSet.{u}) ⟶ X))

/-- The vertex criterion behind HTT Proposition 6.5.2.14: an object of `X` is `S`-local exactly
when its image under `θ` is a `T`-local object of `P` which is hypercomplete in the full
subcategory of `T`-local objects. -/
theorem isLocal_iff_mem_hypercompletion (hθ : SSet.categoricalEquivalences θ)
    (hT : ∀ t ∈ T, ∃ s ∈ S, Nonempty (arrowOf (s ≫ θ) ≅ arrowOf t))
    (hS : ∀ x : X _⦋0⦌, IsLocal T (θ.app (op ⦋0⦌) x) →
      (∀ s ∈ S, Subcomplex.range (s ≫ θ) ≤ localSubcategory T →
        IsEquivalenceEdge (representedEdge x s)) → IsLocal S x)
    (hconn : ∀ (s : (Δ[1] : SSet.{u}) ⟶ X) (g : (Δ[1] : SSet.{u}) ⟶ (localSubcategory T : SSet.{u})),
      g ≫ (localSubcategory T).ι = s ≫ θ → (s ∈ S ↔ g ∈ infinityConnectiveEdges _))
    (x : X _⦋0⦌) :
    IsLocal S x ↔ ∃ h : IsLocal T (θ.app (op ⦋0⦌) x),
      (⟨θ.app (op ⦋0⦌) x, (mem_localSubcategory_iff T _).2 h⟩ :
        (localSubcategory T : SSet.{u}) _⦋0⦌) ∈
        (hypercompletion (localSubcategory T : SSet.{u})).obj (op ⦋0⦌) := by
  have hgeo := (SimplicialMap.isGeometricEquivalence_iff θ).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences θ hθ)
  have hθff : SimplicialMap.IsFullyFaithful θ := hgeo.1
  have hess : (mapHomotopyCategory θ).EssSurj := hgeo.2
  let ι := (localSubcategory T).ι
  have hιff : SimplicialMap.IsFullyFaithful ι := isFullyFaithful_fullSubcategory_ι _
  constructor
  · intro hx
    have hTx : IsLocal T (θ.app (op ⦋0⦌) x) := fun t ht ↦ by
      obtain ⟨s, hs, ⟨e⟩⟩ := hT t ht
      exact (isEquivalenceEdge_representedEdge_iff_of_arrowIso e _).1
        ((isEquivalenceEdge_representedEdge_comp_iff hθff s x).1 (hx s hs))
    refine ⟨hTx, ?_⟩
    rw [mem_hypercompletion_vertex_iff]
    intro g hg
    have := hθff.ordinary.some.full
    obtain ⟨A, ⟨eA⟩⟩ := Functor.EssSurj.mem_essImage (F := (mapHomotopyCategory θ).mapArrow) (arrowOf (g ≫ ι))
    obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom A.hom
    let s := SSet.yonedaEquiv.symm e.edge
    obtain ⟨eS⟩ := arrowOf_yonedaEquiv_symm e
    let eS' : arrowOf s ≅ A := eS ≪≫ Arrow.isoMk (Iso.refl _) (Iso.refl _) (by
      simp only [Arrow.mk_hom, he, Iso.refl_hom]
      exact (Category.id_comp _).trans (Category.comp_id _).symm)
    let eA' : arrowOf (s ≫ θ) ≅ arrowOf (g ≫ ι) :=
      eqToIso (arrowOf_comp s θ) ≪≫ (mapHomotopyCategory θ).mapArrow.mapIso eS' ≪≫ eA
    have hv (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
        IsLocal T (ι.app (op ⦋0⦌) (g.app (op ⦋0⦌) v)) :=
      (mem_localSubcategory_iff T _).1 (g.app (op ⦋0⦌) v).2
    have hr : Subcomplex.range (s ≫ θ) ≤ localSubcategory T :=
      range_le_fullSubcategory_of_vertices _ _ (forall_vertex_interval
        (isLocal_of_iso (Arrow.leftFunc.mapIso eA').symm (hv _))
        (isLocal_of_iso (Arrow.rightFunc.mapIso eA').symm (hv _)))
    let g' := Subcomplex.lift (s ≫ θ) hr
    have hg' : g' ≫ ι = s ≫ θ := Subcomplex.lift_ι _ _
    obtain ⟨e'⟩ := nonempty_arrowIso_of_isFullyFaithful hιff
      (eqToIso (congrArg arrowOf hg') ≪≫ eA')
    have hs : s ∈ S := (hconn s g' hg').2
      ((mem_infinityConnectiveEdges_iff_of_arrowIso e').2 hg)
    have h₁ := (isEquivalenceEdge_representedEdge_comp_iff hθff s x).1 (hx s hs)
    rw [← hg'] at h₁
    exact (isEquivalenceEdge_representedEdge_iff_of_arrowIso e' _).1
      ((isEquivalenceEdge_representedEdge_comp_iff hιff g' _).2 h₁)
  · rintro ⟨hTx, hH⟩
    rw [mem_hypercompletion_vertex_iff] at hH
    refine hS x hTx fun s hs hr ↦ ?_
    let g := Subcomplex.lift (s ≫ θ) hr
    have hg : g ≫ ι = s ≫ θ := Subcomplex.lift_ι _ _
    have h₁ := hH g ((hconn s g hg).1 hs)
    have h₂ := (isEquivalenceEdge_representedEdge_comp_iff hιff g _).1 h₁
    rw [hg] at h₂
    exact (isEquivalenceEdge_representedEdge_comp_iff hθff s x).2 h₂

/-- **The abstract form of HTT Proposition 6.5.2.14.** Let `θ : X ⟶ P` be a categorical
equivalence, let `Shv ⊆ P` be the full subcategory of the objects which are local for a class `T`,
and let `S` be a class of edges of `X`. Suppose that

* `hT`: every arrow of `T` is isomorphic to the image of an arrow of `S`;
* `hS`: an object of `X` whose image lies in `Shv` is `S`-local as soon as it is local for those
  arrows of `S` whose image lies in `Shv`;
* `hconn`: an arrow of `X` whose image lies in `Shv` belongs to `S` exactly when its image is
  `∞`-connective in `Shv`.

Then `θ` restricts to a categorical equivalence from the full subcategory of `S`-local objects of
`X` onto the hypercompletion `Shv^∧`. -/
theorem exists_categoricalEquivalence_hypercompletion (hθ : SSet.categoricalEquivalences θ)
    (hT : ∀ t ∈ T, ∃ s ∈ S, Nonempty (arrowOf (s ≫ θ) ≅ arrowOf t))
    (hS : ∀ x : X _⦋0⦌, IsLocal T (θ.app (op ⦋0⦌) x) →
      (∀ s ∈ S, Subcomplex.range (s ≫ θ) ≤ localSubcategory T →
        IsEquivalenceEdge (representedEdge x s)) → IsLocal S x)
    (hconn : ∀ (s : (Δ[1] : SSet.{u}) ⟶ X) (g : (Δ[1] : SSet.{u}) ⟶ (localSubcategory T : SSet.{u})),
      g ≫ (localSubcategory T).ι = s ≫ θ → (s ∈ S ↔ g ∈ infinityConnectiveEdges _)) :
    ∃ F : (localSubcategory S : SSet.{u}) ⟶
        (hypercompletion (localSubcategory T : SSet.{u}) : SSet.{u}),
      F ≫ (hypercompletion _).ι ≫ (localSubcategory T).ι = (localSubcategory S).ι ≫ θ ∧
        SSet.categoricalEquivalences F := by
  have hV := isLocal_iff_mem_hypercompletion θ T S hθ hT hS hconn
  have hgeo := (SimplicialMap.isGeometricEquivalence_iff θ).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences θ hθ)
  have hθff : SimplicialMap.IsFullyFaithful θ := hgeo.1
  have hess : (mapHomotopyCategory θ).EssSurj := hgeo.2
  let Sh := (localSubcategory T : SSet.{u})
  let ι := (localSubcategory T).ι
  let ιH := (hypercompletion Sh).ι
  have hιff : SimplicialMap.IsFullyFaithful ι := isFullyFaithful_fullSubcategory_ι _
  have hιHff : SimplicialMap.IsFullyFaithful ιH := isFullyFaithful_fullSubcategory_ι _
  have hA (v : (localSubcategory S : SSet.{u}) _⦋0⦌) : IsLocal S v.val :=
    (mem_localSubcategory_iff S _).1 v.2
  have hr₀ : Subcomplex.range ((localSubcategory S).ι ≫ θ) ≤ localSubcategory T :=
    range_le_fullSubcategory_of_vertices _ _ fun v ↦ ((hV v.val).1 (hA v)).1
  let F₀ := Subcomplex.lift ((localSubcategory S).ι ≫ θ) hr₀
  have hr : Subcomplex.range F₀ ≤ hypercompletion Sh :=
    range_le_fullSubcategory_of_vertices _ _ fun v ↦
      (mem_hypercompletion_vertex_iff _).1 ((hV v.val).1 (hA v)).2
  let F := Subcomplex.lift F₀ hr
  have hF : F ≫ ιH ≫ ι = (localSubcategory S).ι ≫ θ := by
    rw [← Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι]
  refine ⟨F, hF, categoricalEquivalences_of_isFullyFaithful ?_ ⟨fun y ↦ ?_⟩⟩
  · refine isFullyFaithful_of_comp (hιHff.comp hιff) ?_
    rw [hF]
    exact (isFullyFaithful_fullSubcategory_ι _).comp hθff
  · induction y using HomotopyCategory.rec with
    | mk y =>
    obtain ⟨A, ⟨iA⟩⟩ := Functor.EssSurj.mem_essImage (F := mapHomotopyCategory θ)
      (HomotopyCategory.mk (ι.app (op ⦋0⦌) (ιH.app (op ⦋0⦌) y)))
    induction A using HomotopyCategory.rec with
    | mk x =>
    change HomotopyCategory.mk (θ.app (op ⦋0⦌) x) ≅ _ at iA
    have hTx : IsLocal T (θ.app (op ⦋0⦌) x) :=
      isLocal_of_iso iA.symm ((mem_localSubcategory_iff T _).1 (ιH.app (op ⦋0⦌) y).2)
    let w : Sh _⦋0⦌ := ⟨θ.app (op ⦋0⦌) x, (mem_localSubcategory_iff T _).2 hTx⟩
    obtain ⟨iw⟩ := nonempty_iso_of_isFullyFaithful hιff (y := w) (y' := ιH.app (op ⦋0⦌) y) iA
    have hw : w ∈ (hypercompletion Sh).obj (op ⦋0⦌) := by
      rw [mem_hypercompletion_vertex_iff] at ⊢
      exact isLocal_of_iso iw.symm ((mem_hypercompletion_vertex_iff _).1 y.2)
    have hx : IsLocal S x := (hV x).2 ⟨hTx, hw⟩
    let xv : (localSubcategory S : SSet.{u}) _⦋0⦌ := ⟨x, (mem_localSubcategory_iff S _).2 hx⟩
    obtain ⟨i⟩ := nonempty_iso_of_isFullyFaithful hιHff (y := F.app (op ⦋0⦌) xv) (y' := y) iw
    exact ⟨HomotopyCategory.mk xv, ⟨i⟩⟩

end Main

end HypercompletePresentation

end

end HigherToposTheory
