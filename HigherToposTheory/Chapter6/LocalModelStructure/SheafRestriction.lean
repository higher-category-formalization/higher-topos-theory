module

public import HigherToposTheory.Chapter6.LocalModelStructure.SieveComparison
public import HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheavesComparison

import Mathlib.AlgebraicTopology.ModelCategory.Homotopy
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
import HigherToposTheory.Chapter6.TopologicalLocalizations.PresheafLocalization
import all HigherToposTheory.Chapter6.HypercompleteModelPresentation
import all HigherToposTheory.Chapter6.LocalModelStructure.SimplicialEnrichment

/-!
# Restriction of locality to edges over sheaves (`hrestrict`)

Discharges the input `hrestrict` of
`HigherToposTheory.LocalModelStructure.exists_categoricalEquivalence_hypercompletion_localModel_injective`
for [HTT Proposition 6.5.2.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=688), printed
pp. 670–671.

## Main results

* `weakEquivalence_of_homotopyEquiv`: a homotopy equivalence between bifibrant objects of a model
  category is a weak equivalence (the converse of Whitehead's theorem).
* `localEquivalence_of_forall_fibrant_mapping`: a morphism between injective-bifibrant simplicial
  presheaves is a local equivalence once it induces weak homotopy equivalences on simplicial mapping
  spaces into every locally fibrant object.
* `mem_localEquivalenceEdges_iff_mem_arrowsInvertedBy`: an edge of `N(A'°)` is a local equivalence
  if and only if every `S`-local object of `N(A'°)` is local for it.
* `isLocal_of_isLocal_over_sheavesOnSite`: discharges `hrestrict` via sheafification
  `L : P(N(C)) ⟶ Shv(N(C))`.
* `exists_categoricalEquivalence_hypercompletion_localModel_injective_of_hconn`: HTT Proposition
  6.5.2.14 for `N(A°)` with both `hsieveθ` and `hrestrict` discharged, leaving only `hconn`.
-/

@[expose] public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet Opposite
open MonoidalCategory
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.LocalEquivalences HigherToposTheory.HypercompletePresentation
open HigherToposTheory.SiteSheaves
open scoped Simplicial

universe u

set_option backward.isDefEq.respectTransparency false

namespace HigherToposTheory.LocalModelStructure

noncomputable section

section HomotopyEquiv

variable {D : Type*} [Category D] [ModelCategory D]

private theorem weakEquivalence_of_leftHomotopyRel_id {Z : D} {h : Z ⟶ Z}
    (hh : LeftHomotopyRel h (𝟙 Z)) : WeakEquivalence h := by
  obtain ⟨Q, ⟨H⟩⟩ := hh
  have hi₀ : WeakEquivalence Q.i₀ :=
    weakEquivalence_of_postcomp_of_fac Q.i₀_π
  have hi₁ : WeakEquivalence Q.i₁ :=
    weakEquivalence_of_postcomp_of_fac Q.i₁_π
  have hH : WeakEquivalence H.h :=
    weakEquivalence_of_precomp_of_fac H.h₁
  rw [← H.h₀]
  infer_instance

/-- **Converse of Whitehead's theorem in a model category.** A homotopy equivalence between
bifibrant objects is a weak equivalence. -/
theorem weakEquivalence_of_homotopyEquiv {X Y : D} [IsCofibrant X] [IsCofibrant Y]
    [IsFibrant X] [IsFibrant Y] {f : X ⟶ Y} {g : Y ⟶ X}
    (hfg : LeftHomotopyRel (f ≫ g) (𝟙 X)) (hgf : LeftHomotopyRel (g ≫ f) (𝟙 Y)) :
    WeakEquivalence f := by
  let d := factorizationData (cofibrations D) (trivialFibrations D) f
  have hi_cof : Cofibration d.i := (cofibration_iff _).2 d.hi
  have hp_fib : Fibration d.p := (fibration_iff _).2 d.hp.1
  have hp_weq : WeakEquivalence d.p := (weakEquivalence_iff _).2 d.hp.2
  have hZ_cof : IsCofibrant d.Z := isCofibrant_of_cofibration d.i
  have hZ_fib : IsFibrant d.Z := isFibrant_of_fibration d.p
  let g' : d.Z ⟶ X := d.p ≫ g
  have hig' : LeftHomotopyRel (d.i ≫ g') (𝟙 X) := by
    simpa [g', ← Category.assoc, d.fac] using hfg
  have hg'i : LeftHomotopyRel (g' ≫ d.i) (𝟙 d.Z) := by
    have h1 : RightHomotopyRel (g ≫ f) (𝟙 Y) :=
      (leftHomotopyRel_iff_rightHomotopyRel).1 hgf
    have h2 : RightHomotopyRel (d.p ≫ (g ≫ f)) (d.p ≫ 𝟙 Y) := h1.precomp d.p
    have h3 : LeftHomotopyRel ((g' ≫ d.i) ≫ d.p) (𝟙 d.Z ≫ d.p) := by
      rw [leftHomotopyRel_iff_rightHomotopyRel]
      simpa [g', Category.assoc, d.fac] using h2
    rw [← LeftHomotopyClass.mk_eq_mk_iff] at h3 ⊢
    exact (LeftHomotopyClass.postcomp_bijective_of_fibration_of_weakEquivalence d.Z d.p).1 h3
  obtain ⟨P, hP⟩ := PathObject.exists_very_good X
  have hp0_triv : trivialFibrations D P.p₀ :=
    ⟨(fibration_iff _).1 inferInstance, (weakEquivalence_iff _).1 inferInstance⟩
  have hlp : HasLiftingProperty d.i P.p₀ :=
    hasLiftingProperty_of_wfs d.i P.p₀ d.hi hp0_triv
  let h : P.RightHomotopy (d.i ≫ g') (𝟙 X) :=
    ((leftHomotopyRel_iff_rightHomotopyRel).1 hig').rightHomotopy P
  have sq : CommSq h.h d.i P.p₀ g' := ⟨h.h₀⟩
  let H := sq.lift
  let r : d.Z ⟶ X := H ≫ P.p₁
  have hir : d.i ≫ r = 𝟙 X := by
    dsimp only [r, H]
    rw [sq.fac_left_assoc, h.h₁]
  have hr_rel : RightHomotopyRel g' r :=
    ⟨P, ⟨{ h := H, h₀ := sq.fac_right, h₁ := rfl }⟩⟩
  have hri : LeftHomotopyRel (r ≫ d.i) (𝟙 d.Z) := by
    have h1 : LeftHomotopyRel g' r := (leftHomotopyRel_iff_rightHomotopyRel).2 hr_rel
    have h2 : LeftHomotopyRel (g' ≫ d.i) (r ≫ d.i) := h1.postcomp d.i
    exact h2.symm.trans hg'i
  have hri_weq : WeakEquivalence (r ≫ d.i) := weakEquivalence_of_leftHomotopyRel_id hri
  have hret : RetractArrow d.i (r ≫ d.i) :=
    { i := Arrow.homMk d.i (𝟙 d.Z) (by simp [← Category.assoc, hir])
      r := Arrow.homMk r (𝟙 d.Z) (by simp)
      retract := by ext <;> simp [hir] }
  have hi_weq : WeakEquivalence d.i :=
    (weakEquivalence_iff _).2 ((weakEquivalences D).of_retract hret ((weakEquivalence_iff _).1 hri_weq))
  rw [← d.fac]
  infer_instance

end HomotopyEquiv

variable {C : Type u} [SmallCategory C]

attribute [local instance] diagramSimplicialEnrichment kanQuillenModelCategory

local notation "preₘ" => eHomWhiskerRight SSet

section MappingDetection

private theorem exists_edge_of_sameComponent {X : SSet.{u}} [X.KanComplex] {x x' : X _⦋0⦌}
    (h : π₀.mk x = π₀.mk x') : Nonempty (Edge x x') := by
  let : IsGroupoid X.HomotopyCategory := homotopyCategory_isGroupoid_of_kanComplex
  have hRel := (π₀.mk_eq_mk_iff x x').1 h
  clear h
  have hHom : Nonempty (SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk x') := by
    induction hRel with
    | rel _ _ he =>
      obtain ⟨e⟩ := he
      exact ⟨homMk e⟩
    | refl _ => exact ⟨𝟙 _⟩
    | symm _ _ _ he =>
      obtain ⟨e⟩ := he
      exact ⟨inv e⟩
    | trans _ _ _ _ _ h₁ h₂ =>
      obtain ⟨e⟩ := h₁
      obtain ⟨f⟩ := h₂
      exact ⟨e ≫ f⟩
  obtain ⟨f⟩ := hHom
  obtain ⟨e, _⟩ := exists_edge_of_homotopyCategory_hom f
  exact ⟨e⟩

/-- Objectwise tensor `X ⊗ K` of a simplicial presheaf `X` with a simplicial set `K`. -/
private abbrev ssetTensor (X : Cᵒᵖ ⥤ SSet.{u}) (K : SSet.{u}) : Cᵒᵖ ⥤ SSet.{u} :=
  ((diagramTensorBifunctor Cᵒᵖ).obj X).obj K

private abbrev ssetTensorMapRight (X : Cᵒᵖ ⥤ SSet.{u}) {K L : SSet.{u}} (g : K ⟶ L) :
    ssetTensor X K ⟶ ssetTensor X L :=
  ((diagramTensorBifunctor Cᵒᵖ).obj X).map g

private abbrev ssetTensorPtIso (X : Cᵒᵖ ⥤ SSet.{u}) :
    X ≅ ssetTensor X (Δ[0] : SSet.{u}) :=
  NatIso.ofComponents
    (fun V ↦
      { hom := CartesianMonoidalCategory.lift (𝟙 (X.obj V))
          (stdSimplex.isTerminalObj₀.from (X.obj V))
        inv := CartesianMonoidalCategory.fst (X.obj V) (Δ[0] : SSet.{u})
        hom_inv_id := CartesianMonoidalCategory.lift_fst _ _
        inv_hom_id := by
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _ })
    fun f ↦ by
      apply CartesianMonoidalCategory.hom_ext
      · ext m x; rfl
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The canonical simplicial cylinder `X ⊗ Δ[1]` in the local model structure `M`. -/
private abbrev simplicialCylinder (J : GrothendieckTopology C) (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
    (X : Cᵒᵖ ⥤ SSet.{u}) :
    letI := M
    Cylinder X :=
  letI := M
  let iso0 := ssetTensorPtIso X
  let i₀ : X ⟶ ssetTensor X (Δ[1] : SSet.{u}) :=
    iso0.hom ≫ ssetTensorMapRight X (stdSimplex.δ (1 : Fin 2))
  let i₁ : X ⟶ ssetTensor X (Δ[1] : SSet.{u}) :=
    iso0.hom ≫ ssetTensorMapRight X (stdSimplex.δ (0 : Fin 2))
  let π : ssetTensor X (Δ[1] : SSet.{u}) ⟶ X :=
    (diagramSimplicialTensorCotensor Cᵒᵖ).simplexProjection X 1 ≫ iso0.inv
  have hπ0 : ssetTensorMapRight X (stdSimplex.δ (1 : Fin 2)) ≫
      (diagramSimplicialTensorCotensor Cᵒᵖ).simplexProjection X 1 = 𝟙 _ := by
    apply NatTrans.ext; funext V
    change (X.obj V ◁ stdSimplex.δ (1 : Fin 2)) ≫
      (X.obj V ◁ stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) = 𝟙 _
    rw [← MonoidalCategory.whiskerLeft_comp, stdSimplex.isTerminalObj₀.hom_ext
      (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 _),
      MonoidalCategory.whiskerLeft_id]
  have hπ1 : ssetTensorMapRight X (stdSimplex.δ (0 : Fin 2)) ≫
      (diagramSimplicialTensorCotensor Cᵒᵖ).simplexProjection X 1 = 𝟙 _ := by
    apply NatTrans.ext; funext V
    change (X.obj V ◁ stdSimplex.δ (0 : Fin 2)) ≫
      (X.obj V ◁ stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) = 𝟙 _
    rw [← MonoidalCategory.whiskerLeft_comp, stdSimplex.isTerminalObj₀.hom_ext
      (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 _),
      MonoidalCategory.whiskerLeft_id]
  have hπ_weq : WeakEquivalence π := by
    have hp : WeakEquivalence ((diagramSimplicialTensorCotensor Cᵒᵖ).simplexProjection X 1) := by
      rw [weakEquivalence_iff, hMw]
      exact diagramWeakEquivalences_le_localEquivalences J _
        (diagramWeakEquivalences_simplexProjection Cᵒᵖ X 1)
    dsimp only [π]
    infer_instance
  { I := ssetTensor X (Δ[1] : SSet.{u})
    i₀ := i₀
    i₁ := i₁
    π := π
    i₀_π := by simp only [i₀, π, Category.assoc, reassoc_of% hπ0, iso0.hom_inv_id]
    i₁_π := by simp only [i₁, π, Category.assoc, reassoc_of% hπ1, iso0.hom_inv_id]
    weakEquivalence_π := hπ_weq }

/-- The vertex of `Maps(X, Z)` corresponding to `f : X ⟶ Z`. -/
private abbrev mapVertex {X Z : Cᵒᵖ ⥤ SSet.{u}} (f : X ⟶ Z) :
    (simplicialPresheafMappingSpace X Z) _⦋0⦌ :=
  (ssetTensorPtIso X).inv ≫ f

private theorem mapVertex_pre {A B Z : Cᵒᵖ ⥤ SSet.{u}} (i : A ⟶ B) (t : B ⟶ Z) :
    (preₘ i Z).app (op ⦋0⦌) (mapVertex t) = mapVertex (i ≫ t) := by
  apply NatTrans.ext; funext V; ext n ⟨x, u⟩; rfl

private theorem mapVertex_post {A X Y : Cᵒᵖ ⥤ SSet.{u}} (t : A ⟶ X) (p : X ⟶ Y) :
    (eHomWhiskerLeft SSet.{u} A p).app (op ⦋0⦌) (mapVertex t) = mapVertex (t ≫ p) := by
  apply NatTrans.ext; funext V; ext n ⟨x, u⟩; rfl

private theorem mapVertex_app {X Z : Cᵒᵖ ⥤ SSet.{u}} (f : X ⟶ Z) :
    (mapVertex f : ssetTensor X (Δ[0] : SSet.{u}) ⟶ Z) =
      (ssetTensorPtIso X).inv ≫ f := rfl

/-- An edge in `Maps(X, Z)` between `mapVertex u` and `mapVertex v` induces a `LeftHomotopyRel`
in the local model structure `M`. -/
private theorem leftHomotopyRel_of_edge (J : GrothendieckTopology C)
    (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
    {X Z : Cᵒᵖ ⥤ SSet.{u}} {u v : X ⟶ Z}
    (e : (simplicialPresheafMappingSpace X Z).Edge (mapVertex u) (mapVertex v)) :
    letI := M
    LeftHomotopyRel u v := by
  let := M
  let P := simplicialCylinder J M hMw X
  let H : P.I ⟶ Z := e.edge
  have h0 : P.i₀ ≫ H = u := by
    have hsrc : ssetTensorMapRight X (stdSimplex.δ (1 : Fin 2)) ≫ H = mapVertex u :=
      e.src_eq
    change (ssetTensorPtIso X).hom ≫ ssetTensorMapRight X (stdSimplex.δ (1 : Fin 2)) ≫ H = u
    rw [hsrc, mapVertex_app, Iso.hom_inv_id_assoc]
  have h1 : P.i₁ ≫ H = v := by
    have htgt : ssetTensorMapRight X (stdSimplex.δ (0 : Fin 2)) ≫ H = mapVertex v :=
      e.tgt_eq
    change (ssetTensorPtIso X).hom ≫ ssetTensorMapRight X (stdSimplex.δ (0 : Fin 2)) ≫ H = v
    rw [htgt, mapVertex_app, Iso.hom_inv_id_assoc]
  exact ⟨P, ⟨{ h := H, h₀ := h0, h₁ := h1 }⟩⟩

/-- **Mapping-space detection of local equivalences.** A morphism between simplicial presheaves
that induces weak homotopy equivalences on simplicial mapping spaces into every locally fibrant
object is a local equivalence. -/
theorem localEquivalence_of_forall_fibrant_mapping (J : GrothendieckTopology C)
    (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
    {a b : Cᵒᵖ ⥤ SSet.{u}} (f : a ⟶ b)
    (h : ∀ Z : Cᵒᵖ ⥤ SSet.{u}, (letI := M; IsFibrant Z) →
      simplicialGeometricWeakEquivalences (preₘ f Z)) :
    IsLocalEquivalence J f := by
  let := M
  let T := diagramSimplicialTensorCotensor Cᵒᵖ
  have hTM : T.IsModelCompatible := isModelCompatible_local J M hMcof hMw
  have ha_cof : IsCofibrant a := isCofibrant_of_injectiveCofibrations Cᵒᵖ hMcof a
  have hb_cof : IsCofibrant b := isCofibrant_of_injectiveCofibrations Cᵒᵖ hMcof b
  -- Take M-fibrant replacements of a and b
  let da := factorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _)
    (terminal.from a)
  let db := factorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _)
    (terminal.from b)
  have hRa_fib : IsFibrant da.Z := by
    rw [isFibrant_iff, fibration_iff]
    rw [terminal.hom_ext (terminal.from da.Z) da.p]
    exact da.hp
  have hRb_fib : IsFibrant db.Z := by
    rw [isFibrant_iff, fibration_iff]
    rw [terminal.hom_ext (terminal.from db.Z) db.p]
    exact db.hp
  have hRa_cof : IsCofibrant da.Z := isCofibrant_of_injectiveCofibrations Cᵒᵖ hMcof da.Z
  have hRb_cof : IsCofibrant db.Z := isCofibrant_of_injectiveCofibrations Cᵒᵖ hMcof db.Z
  have hja_weq : WeakEquivalence da.i := (weakEquivalence_iff _).2 da.hi.2
  have hjb_weq : WeakEquivalence db.i := (weakEquivalence_iff _).2 db.hi.2
  have hlp : HasLiftingProperty da.i (terminal.from db.Z) :=
    hasLiftingProperty_of_wfs da.i (terminal.from db.Z) da.hi
      ((fibration_iff _).1 hRb_fib)
  have sq : CommSq (f ≫ db.i) da.i (terminal.from db.Z) (terminal.from da.Z) :=
    ⟨terminal.hom_ext _ _⟩
  let Rf : da.Z ⟶ db.Z := sq.lift
  have hRf_comm : da.i ≫ Rf = f ≫ db.i := sq.fac_left
  -- For every M-fibrant Z, preₘ Rf Z is a weak homotopy equivalence
  have hpre_Rf : ∀ Z : Cᵒᵖ ⥤ SSet.{u}, IsFibrant Z →
      simplicialGeometricWeakEquivalences (preₘ Rf Z) := fun Z hZ ↦ by
    have hja_iso : IsIso ((weakEquivalences (Cᵒᵖ ⥤ SSet.{u})).Q.map da.i) :=
      Localization.inverts _ _ da.i da.hi.2
    have hjb_iso : IsIso ((weakEquivalences (Cᵒᵖ ⥤ SSet.{u})).Q.map db.i) :=
      Localization.inverts _ _ db.i db.hi.2
    have hja_w : simplicialGeometricWeakEquivalences (preₘ da.i Z) :=
      (isIso_derivedMappingInto_map_iff T hTM Z da.i).1 inferInstance
    have hjb_w : simplicialGeometricWeakEquivalences (preₘ db.i Z) :=
      (isIso_derivedMappingInto_map_iff T hTM Z db.i).1 inferInstance
    have hf_w : simplicialGeometricWeakEquivalences (preₘ f Z) := h Z hZ
    have hcomp_eq : preₘ Rf Z ≫ preₘ da.i Z = preₘ db.i Z ≫ preₘ f Z := by
      rw [← eHomWhiskerRight_comp, ← eHomWhiskerRight_comp, hRf_comm]
    have hcomp_w : simplicialGeometricWeakEquivalences (preₘ Rf Z ≫ preₘ da.i Z) := by
      rw [hcomp_eq]
      exact simplicialGeometricWeakEquivalences.comp_mem _ _ hjb_w hf_w
    have : WeakEquivalence (preₘ da.i Z) := (weakEquivalence_iff _).2 hja_w
    have : WeakEquivalence (preₘ Rf Z ≫ preₘ da.i Z) := (weakEquivalence_iff _).2 hcomp_w
    exact (weakEquivalence_iff _).1
      (weakEquivalence_of_postcomp_of_fac (f := preₘ Rf Z) (g := preₘ da.i Z) rfl)
  have hbij : ∀ Z : Cᵒᵖ ⥤ SSet.{u}, IsFibrant Z →
      Function.Bijective (mapπ₀ (preₘ Rf Z)) := fun Z hZ ↦
    (isIso_iff_bijective (π₀Functor.map (preₘ Rf Z))).1
      (simplicialGeometricWeakEquivalences_invertedBy_components _ (hpre_Rf Z hZ))
  have hKan : ∀ X Z : Cᵒᵖ ⥤ SSet.{u}, IsCofibrant X → IsFibrant Z →
      (simplicialPresheafMappingSpace X Z).KanComplex := fun X Z hX hZ ↦
    IsSimplicialModelCategory.kanComplex_eHom ⟨T, hTM⟩ X Z
  have : (simplicialPresheafMappingSpace da.Z da.Z).KanComplex := hKan da.Z da.Z hRa_cof hRa_fib
  have : (simplicialPresheafMappingSpace db.Z da.Z).KanComplex := hKan db.Z da.Z hRb_cof hRa_fib
  have : (simplicialPresheafMappingSpace da.Z db.Z).KanComplex := hKan da.Z db.Z hRa_cof hRb_fib
  have : (simplicialPresheafMappingSpace db.Z db.Z).KanComplex := hKan db.Z db.Z hRb_cof hRb_fib
  -- Find g : db.Z ⟶ da.Z such that Rf ≫ g is homotopic to 𝟙 da.Z
  obtain ⟨c, hc⟩ := (hbij da.Z hRa_fib).2 (π₀.mk (mapVertex (𝟙 da.Z)))
  obtain ⟨v, rfl⟩ := π₀.mk_surjective c
  let g : db.Z ⟶ da.Z := (ssetTensorPtIso db.Z).hom ≫ v
  have hv : mapVertex g = v := by
    change (ssetTensorPtIso db.Z).inv ≫ (ssetTensorPtIso db.Z).hom ≫ v = v
    rw [Iso.inv_hom_id_assoc]
  rw [← hv, mapπ₀_mk, mapVertex_pre] at hc
  obtain ⟨e1⟩ := exists_edge_of_sameComponent hc
  have hRfg : LeftHomotopyRel (Rf ≫ g) (𝟙 da.Z) := leftHomotopyRel_of_edge J M hMw e1
  -- Push e1 forward along Rf to get π₀.mk (mapVertex (Rf ≫ g ≫ Rf)) = π₀.mk (mapVertex Rf)
  have he2 : π₀.mk (mapVertex (Rf ≫ (g ≫ Rf))) = π₀.mk (mapVertex (Rf ≫ 𝟙 db.Z)) := by
    have hpost : mapπ₀ (eHomWhiskerLeft SSet.{u} da.Z Rf) (π₀.mk (mapVertex (Rf ≫ g))) =
        mapπ₀ (eHomWhiskerLeft SSet.{u} da.Z Rf) (π₀.mk (mapVertex (𝟙 da.Z))) :=
      congrArg (mapπ₀ (eHomWhiskerLeft SSet.{u} da.Z Rf)) hc
    rw [mapπ₀_mk, mapπ₀_mk, mapVertex_post, mapVertex_post, Category.assoc, Category.id_comp] at hpost
    simpa only [Category.comp_id] using hpost
  have hgf_pi0 : π₀.mk (mapVertex (g ≫ Rf)) = π₀.mk (mapVertex (𝟙 db.Z)) := by
    apply (hbij db.Z hRb_fib).1
    simpa only [mapπ₀_mk, mapVertex_pre] using he2
  obtain ⟨e2⟩ := exists_edge_of_sameComponent hgf_pi0
  have hgRf : LeftHomotopyRel (g ≫ Rf) (𝟙 db.Z) := leftHomotopyRel_of_edge J M hMw e2
  have hRf_weq : WeakEquivalence Rf := weakEquivalence_of_homotopyEquiv hRfg hgRf
  have hf_weq : WeakEquivalence f := by
    have h1 : WeakEquivalence (da.i ≫ Rf) := inferInstance
    rw [hRf_comm] at h1
    exact weakEquivalence_of_postcomp_of_fac (f := f) (g := db.i) rfl
  change localEquivalences J f
  rw [← hMw]
  exact (weakEquivalence_iff f).1 hf_weq

/-- **Saturation of `localEquivalenceEdges J I`.** An edge of `N(A'°)` is a local equivalence
exactly when every `S`-local object of `N(A'°)` is local for it. -/
theorem mem_localEquivalenceEdges_iff_mem_arrowsInvertedBy (J : GrothendieckTopology C)
    (M I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (s : (Δ[1] : SSet.{u + 1}) ⟶ bifibrantNerve I) :
    s ∈ localEquivalenceEdges J I ↔
      s ∈ arrowsInvertedBy (localObjects (localEquivalenceEdges J I)) := by
  have : (bifibrantNerve I).Quasicategory := bifibrantNerve_quasicategory C I hIcof hIw
  constructor
  · intro hs z hz
    exact hz s hs
  · intro hs
    change IsLocalEquivalence J (edgePresheafMap I s)
    apply localEquivalence_of_forall_fibrant_mapping J M hMcof hMw
    intro Z hZM
    have hZ_cof : (letI := M; IsCofibrant Z) :=
      letI := M; isCofibrant_of_injectiveCofibrations Cᵒᵖ hMcof Z
    have hZI : BifibrantFor I Z :=
      bifibrantFor_injective_of_local J M I hMcof hMw hIcof hIw ⟨hZ_cof, hZM⟩
    let z := bifibrantVertex I hZI
    have hz_local : IsLocal (localEquivalenceEdges J I) z :=
      (isFibrant_local_iff_isLocal_nerve J M I hMcof hMw hIcof hIw z).1
        (by rw [vertexPresheaf_bifibrantVertex]; exact hZM)
    have hrep := hs z hz_local
    have hmap := (nerveMappingComparison I hIcof hIw z s).1 hrep
    rwa [vertexPresheaf_bifibrantVertex] at hmap

end MappingDetection

section SheafRestriction

private theorem isEquivalenceEdge_representedEdge_of_commSq_left {X : SSet.{u}} [X.Quasicategory]
    {a b c d : X _⦋0⦌} (u : Edge a b) (v : Edge c d) (p : Edge a c) (q : Edge b d)
    (hsq : homMk u ≫ homMk q = homMk p ≫ homMk v) (z : X _⦋0⦌)
    (hp : IsEquivalenceEdge (representedEdge z (SSet.yonedaEquiv.symm p.edge)))
    (hq : IsEquivalenceEdge (representedEdge z (SSet.yonedaEquiv.symm q.edge))) :
    IsEquivalenceEdge (representedEdge z (SSet.yonedaEquiv.symm u.edge)) ↔
      IsEquivalenceEdge (representedEdge z (SSet.yonedaEquiv.symm v.edge)) := by
  rw [isEquivalenceEdge_representedEdge_iff, isEquivalenceEdge_representedEdge_iff,
    isIso_preHom_eEdge_iff, isIso_preHom_eEdge_iff]
  rw [isEquivalenceEdge_representedEdge_iff, isIso_preHom_eEdge_iff] at hp hq
  let F := hoToForgetEnrichment X
  have hw := congrArg (fun k ↦ eHomWhiskerRight SimplicialGeometricHomotopyCategory (F.map k)
    (eVertex X z)) hsq
  simp only [Functor.map_comp, eHomWhiskerRight_comp] at hw
  constructor
  · intro hu
    have hcomp : IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory
        (F.map (homMk v)) (eVertex X z) ≫
        eHomWhiskerRight SimplicialGeometricHomotopyCategory
        (F.map (homMk p)) (eVertex X z)) := by
      rw [← hw]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ hq hu
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hp hcomp
  · intro hv
    have hcomp : IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory
        (F.map (homMk q)) (eVertex X z) ≫
        eHomWhiskerRight SimplicialGeometricHomotopyCategory
        (F.map (homMk u)) (eVertex X z)) := by
      rw [hw]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ hv hp
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ hq hcomp

/-- **Discharges `hrestrict` for `injectivePresheafComparison`.** An object of `N(A'°)` whose image
under `θ` lies in `Shv(N(C))` is local for all local equivalences as soon as it is local for those
local equivalences whose images lie in `Shv(N(C))`. -/
theorem isLocal_of_isLocal_over_sheavesOnSite (J : GrothendieckTopology C)
    (M I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (x : (bifibrantNerve I) _⦋0⦌)
    (hx : (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌) x ∈
      (SiteSheaves.sheavesOnSite (nerveTopology J)).obj (op ⦋0⦌))
    (h : ∀ s ∈ localEquivalenceEdges J I,
      Subcomplex.range (s ≫ injectivePresheafComparison C I hIcof hIw) ≤
        SiteSheaves.sheavesOnSite (nerveTopology J) →
        IsEquivalenceEdge (representedEdge x s)) :
    IsLocal (localEquivalenceEdges J I) x := by
  let θ := injectivePresheafComparison C I hIcof hIw
  have : (bifibrantNerve I).Quasicategory := bifibrantNerve_quasicategory C I hIcof hIw
  have hθ : SSet.categoricalEquivalences θ :=
    injectivePresheafComparison_categoricalEquivalence C I hIcof hIw
  have hgeo := (SimplicialMap.isGeometricEquivalence_iff θ).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences θ hθ)
  have hθff : SimplicialMap.IsFullyFaithful θ := hgeo.1
  have : (mapHomotopyCategory θ).EssSurj := hgeo.2
  have : (mapHomotopyCategory θ).Full := hθff.ordinary.some.full
  -- Obtain sheafification left adjoint L : P(N(C)) ⟶ siteSheaves (nerveTopology J)
  obtain ⟨L, hL⟩ := isReflectiveSubcategory_siteSheaves (nerveTopology J)
  obtain ⟨adj⟩ := hL.nonempty_adjunction
  let ι := (siteSheaves (nerveTopology J)).ι
  have hιff : SimplicialMap.IsFullyFaithful ι := isFullyFaithful_fullSubcategory_ι _
  have : (mapHomotopyCategory ι).Full := hιff.ordinary.some.full
  have : (mapHomotopyCategory ι).Faithful := hιff.ordinary.some.faithful
  have : IsIso adj.counit := Adjunction.counit_isIso_of_R_fully_faithful adj
  -- Every unit component adj.unit.app (mk y) is inverted by every sheaf
  have hunit_local : ∀ {y : (presheaves (nerve C)) _⦋0⦌}
      (e : (presheaves (nerve C)).Edge y (ι.app (op ⦋0⦌) (L.app (op ⦋0⦌) y))),
      homMk e = adj.unit.app (HomotopyCategory.mk y) →
      ∀ z : (presheaves (nerve C)) _⦋0⦌,
        z ∈ (SiteSheaves.sheavesOnSite (nerveTopology J)).obj (op ⦋0⦌) →
        IsEquivalenceEdge (representedEdge z (SSet.yonedaEquiv.symm e.edge)) := by
    intro y e he z hz
    have hLiso : IsIso ((mapHomotopyCategory L).map (homMk e)) := by
      rw [he]
      have htri := adj.left_triangle_components (HomotopyCategory.mk y)
      have hc : IsIso (adj.counit.app ((mapHomotopyCategory L).obj (HomotopyCategory.mk y))) :=
        inferInstance
      exact IsIso.of_isIso_comp_right _
        (adj.counit.app ((mapHomotopyCategory L).obj (HomotopyCategory.mk y)))
    have hmemL : SSet.yonedaEquiv.symm e.edge ∈ invertedArrows L := by
      have : (siteSheaves (nerveTopology J) : SSet.{u + 1}).Quasicategory :=
        fullSubcategory_quasicategory _
      have hcomp : (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge ≫ L))).edge =
          (e.map L).edge := by
        rw [Edge.map_edge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rfl
      have hiso : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge ≫ L)))) :=
        isIso_homMk_of_edge_eq (e.map L) _ hcomp.symm
          (by simpa [mapHomotopyCategory_map_homMk] using hLiso)
      exact (isIso_homMk_iff_nonempty_invStruct _).1 hiso
    rw [invertedArrows_sheafification_eq_stronglySaturatedClosure (nerveTopology J) hL,
      ← isLocalEquivalence_coveringMonos_iff_mem_stronglySaturatedClosure (nerveTopology J)] at hmemL
    have hz' : IsSiteSheaf (nerveTopology J) z := by
      rw [← siteSheaves_eq_sheavesOnSite (nerveTopology J)] at hz
      exact (mem_fullSubcategory_obj_zero _ z).1 hz
    exact hmemL z hz'
  -- Every S-local object z has θ(z) ∈ sheavesOnSite (nerveTopology J)
  have hS_sheaf : ∀ z : (bifibrantNerve I) _⦋0⦌,
      IsLocal (localEquivalenceEdges J I) z →
      θ.app (op ⦋0⦌) z ∈ (SiteSheaves.sheavesOnSite (nerveTopology J)).obj (op ⦋0⦌) := by
    intro z hz
    rw [← siteSheaves_eq_sheavesOnSite (nerveTopology J), mem_fullSubcategory_obj_zero]
    change IsSiteSheaf (nerveTopology J) (θ.app (op ⦋0⦌) z)
    rw [isSiteSheaf_iff_isLocal_coveringSubobjectMaps]
    intro t ht
    obtain ⟨c, S, hS, ⟨e⟩⟩ := exists_arrowIso_sieveEdge_injectivePresheafComparison I hIcof hIw J ht
    have hs : sieveEdge I hIcof hIw S ∈ localEquivalenceEdges J I :=
      sieveEdge_mem_localEquivalenceEdges J I hIcof hIw hS
    exact (isEquivalenceEdge_representedEdge_iff_of_arrowIso e _).1
      ((isEquivalenceEdge_representedEdge_comp_iff hθff _ z).1 (hz _ hs))
  -- Now prove x is s-local for every s ∈ localEquivalenceEdges J I
  intro s hs
  let g : (Δ[1] : SSet.{u + 1}) ⟶ (siteSheaves (nerveTopology J) : SSet.{u + 1}) :=
    (s ≫ θ) ≫ L
  -- Pull g ≫ ι back along θ to an edge s' in bifibrantNerve I
  obtain ⟨A, ⟨eA⟩⟩ := Functor.EssSurj.mem_essImage (F := (mapHomotopyCategory θ).mapArrow)
    (arrowOf (g ≫ ι))
  obtain ⟨e0, he0⟩ := exists_edge_of_homotopyCategory_hom A.hom
  let s' : (Δ[1] : SSet.{u + 1}) ⟶ bifibrantNerve I := SSet.yonedaEquiv.symm e0.edge
  obtain ⟨eS⟩ := arrowOf_yonedaEquiv_symm e0
  let eS' : arrowOf s' ≅ A := eS ≪≫ Arrow.isoMk (Iso.refl _) (Iso.refl _) (by
    simp only [Arrow.mk_hom, he0, Iso.refl_hom]
    exact (Category.id_comp _).trans (Category.comp_id _).symm)
  let eA' : arrowOf (s' ≫ θ) ≅ arrowOf (g ≫ ι) :=
    eqToIso (arrowOf_comp s' θ) ≪≫ (mapHomotopyCategory θ).mapArrow.mapIso eS' ≪≫ eA
  -- Endpoints of s' ≫ θ lie in sheavesOnSite (nerveTopology J)
  have hs'_range : Subcomplex.range (s' ≫ θ) ≤ SiteSheaves.sheavesOnSite (nerveTopology J) := by
    rw [← siteSheaves_eq_sheavesOnSite (nerveTopology J)]
    refine range_le_fullSubcategory_of_vertices _ _ fun v ↦ ?_
    have hv : ∀ w : (Δ[1] : SSet.{u + 1}) _⦋0⦌,
        IsSiteSheaf (nerveTopology J) ((g ≫ ι).app (op ⦋0⦌) w) := fun w ↦
      (mem_fullSubcategory_obj_zero _ _).1 (g.app (op ⦋0⦌) w).2
    obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases k
    · exact isLocal_of_iso (Arrow.leftFunc.mapIso eA').symm (hv _)
    · exact isLocal_of_iso (Arrow.rightFunc.mapIso eA').symm (hv _)
  -- Naturality square of the sheafification unit on vertexEdge (s ≫ θ)
  let uEdge := vertexEdge (s ≫ θ)
  let vEdge := vertexEdge (g ≫ ι)
  obtain ⟨pEdge, hpEdge⟩ := exists_edge_of_homotopyCategory_hom
    (adj.unit.app (HomotopyCategory.mk ((s ≫ θ).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))))
  obtain ⟨qEdge, hqEdge⟩ := exists_edge_of_homotopyCategory_hom
    (adj.unit.app (HomotopyCategory.mk ((s ≫ θ).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))))
  have hsq : homMk uEdge ≫ homMk qEdge = homMk pEdge ≫ homMk vEdge := by
    rw [hpEdge, hqEdge]
    refine (adj.unit.naturality (homMk uEdge)).trans ?_
    congr 1
  -- Show s' ∈ localEquivalenceEdges J I via arrowsInvertedBy
  have hs' : s' ∈ localEquivalenceEdges J I := by
    rw [mem_localEquivalenceEdges_iff_mem_arrowsInvertedBy J M I hMcof hMw hIcof hIw]
    intro z hz
    have hz_sh : θ.app (op ⦋0⦌) z ∈ (SiteSheaves.sheavesOnSite (nerveTopology J)).obj (op ⦋0⦌) :=
      hS_sheaf z hz
    have hpz := hunit_local pEdge hpEdge _ hz_sh
    have hqz := hunit_local qEdge hqEdge _ hz_sh
    have huz : IsEquivalenceEdge (representedEdge (θ.app (op ⦋0⦌) z)
        (SSet.yonedaEquiv.symm uEdge.edge)) := by
      rw [yonedaEquiv_symm_vertexEdge]
      exact (isEquivalenceEdge_representedEdge_comp_iff hθff s z).1 (hz s hs)
    have hvz : IsEquivalenceEdge (representedEdge (θ.app (op ⦋0⦌) z) (g ≫ ι)) := by
      rw [← yonedaEquiv_symm_vertexEdge (g ≫ ι)]
      exact (isEquivalenceEdge_representedEdge_of_commSq_left uEdge vEdge pEdge qEdge hsq
        (θ.app (op ⦋0⦌) z) hpz hqz).1 huz
    exact (isEquivalenceEdge_representedEdge_comp_iff hθff s' z).2
      ((isEquivalenceEdge_representedEdge_iff_of_arrowIso eA' _).2 hvz)
  -- Apply h to s' and transfer back along the naturality square to s
  have hxs' : IsEquivalenceEdge (representedEdge x s') := h s' hs' hs'_range
  have hxv : IsEquivalenceEdge (representedEdge (θ.app (op ⦋0⦌) x)
      (SSet.yonedaEquiv.symm vEdge.edge)) := by
    rw [yonedaEquiv_symm_vertexEdge]
    exact (isEquivalenceEdge_representedEdge_iff_of_arrowIso eA' _).1
      ((isEquivalenceEdge_representedEdge_comp_iff hθff s' x).1 hxs')
  have hxu : IsEquivalenceEdge (representedEdge (θ.app (op ⦋0⦌) x) (s ≫ θ)) := by
    rw [← yonedaEquiv_symm_vertexEdge (s ≫ θ)]
    exact (isEquivalenceEdge_representedEdge_of_commSq_left uEdge vEdge pEdge qEdge hsq
      (θ.app (op ⦋0⦌) x) (hunit_local pEdge hpEdge _ hx) (hunit_local qEdge hqEdge _ hx)).2 hxv
  exact (isEquivalenceEdge_representedEdge_comp_iff hθff s x).2 hxu

/-- **HTT Proposition 6.5.2.14 for `N(A°)` with `hsieveθ` and `hrestrict` discharged.**
Only `hconn` remains. -/
theorem exists_categoricalEquivalence_hypercompletion_localModel_injective_of_hconn
    (J : GrothendieckTopology C) (M I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (hconn : ∀ (s : (Δ[1] : SSet.{u + 1}) ⟶ bifibrantNerve I)
      (g : (Δ[1] : SSet.{u + 1}) ⟶ (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1})),
      g ≫ (SiteSheaves.sheavesOnSite (nerveTopology J)).ι =
        s ≫ injectivePresheafComparison C I hIcof hIw →
        (s ∈ localEquivalenceEdges J I ↔ g ∈ infinityConnectiveEdges _)) :
    ∃ F : bifibrantNerve M ⟶
        (hypercompletion (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1}) :
          SSet.{u + 1}),
      F ≫ (hypercompletion _).ι ≫ (SiteSheaves.sheavesOnSite (nerveTopology J)).ι =
          bifibrantNerveInclusion J M I hMcof hMw hIcof hIw ≫
            injectivePresheafComparison C I hIcof hIw ∧
        SSet.categoricalEquivalences F :=
  exists_categoricalEquivalence_hypercompletion_localModel_injective_of_hrestrict_hconn I hIcof hIw
    J M hMcof hMw
    (fun x hx h ↦ isLocal_of_isLocal_over_sheavesOnSite J M I hMcof hMw hIcof hIw x hx h)
    hconn

end SheafRestriction

end

end HigherToposTheory.LocalModelStructure
