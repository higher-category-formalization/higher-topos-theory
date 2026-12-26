module

public import HigherToposTheory.Chapter6.HypercompleteProperBaseChangeCounterexample
public import HigherToposTheory.Chapter6.LocalModelStructure.ConnectivityComparison
public import HigherToposTheory.Chapter7.HypercompleteCompactObjects
public import HigherToposTheory.Chapter7.HypercompleteGlobalSections
public import HigherToposTheory.Chapter7.SheafLimitEquivalence

import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter6.ConnectivityInvariance
import HigherToposTheory.Chapter6.EffectiveEpimorphisms
import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusConstructionLocal
import HigherToposTheory.Chapter7.SheafTopos
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import all HigherToposTheory.Chapter6.SliceConnectivity

/-!
# Local model structure on simplicial presheaves on a topological space and `Shv(X)^∧`

Formalization of [HTT Remark 6.5.0.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=676)
(April 9, 2017, printed p. 658):

> The Brown–Joyal–Jardine theory of (pre)sheaves of simplicial sets on a topological space `X` is a
> model for the hypercomplete `∞`-topos `Shv(X)^∧`. In many respects, the `∞`-topos `Shv(X)` of
> sheaves of spaces on `X` is better behaved before hypercompletion. We will outline some of the
> advantages of `Shv(X)` in §6.5.4 and in Chapter 7.

## Main results

1. **Isomorphism invariance of hypercompletion**:
   - `isEffectiveEpimorphism_map_iso_iff`, `isNConnective_map_iso_iff`, and
     `mem_infinityConnectiveEdges_comp_iso_iff`: effective epimorphisms and `n`-connective (in
     particular `∞`-connective) morphisms are preserved and reflected by any isomorphism `φ : A ≅ B`
     between quasicategories.
   - `hypercompletion_eq_preimage_of_iso`, `hypercompletionIso`, and
     `hypercompletion_eq_top_iff_of_iso`: `φ : A ≅ B` restricts to a canonical simplicial
     isomorphism `(hypercompletion A : SSet.{u}) ≅ (hypercompletion B : SSet.{u})` commuting with
     the hypercompletion inclusions.

2. **Brown–Joyal–Jardine local model structure on a topological space `X` models `Shv(X)^∧`**:
   - `hypercompletionSheavesOnSiteIsoSheavesOfSpace` and
     `hypercompletionSheavesOnSiteIsoSheavesOfSpaceULift`: transport of `hypercompletion` along the
     Remark 7.3.3.3 isomorphism `sheavesOnSiteIsoSheavesOfSpace e`, identifying
     `Shv(N(Opens X))^∧ ≅ Shv(Y)^∧` for any homeomorphism `e : Y ≃ₜ X` (`Y : Type (u + 1)`), in
     particular `Y = ULift.{u + 1} X`.
   - `exists_categoricalEquivalence_hypercompletion_sheavesOfSpace_localModel_compat`,
     `exists_categoricalEquivalence_hypercompletion_sheavesOfSpace_localModel`,
     `exists_topologicalLocalModelStructure_hypercompletion`, and
     `exists_topologicalLocalModelStructure_hypercompletion_ulift`: specializing HTT Proposition
     6.5.2.14 (`LocalModelStructure.exists_localModelStructure_hypercompletion`) to the open-cover
     site `(Opens X, Opens.grothendieckTopology X)` yields the left proper, combinatorial,
     simplicial Brown–Joyal–Jardine local model structure `M` on `(Opens X)ᵒᵖ ⥤ SSet.{u}` whose
     coherent nerve `LocalModelStructure.bifibrantNerve M` is a hypercomplete `∞`-topos
     categorically equivalent to `Shv(Y)^∧ = (hypercompletion (sheavesOfSpace Y spaces.{u}) : _)`.
   - `exists_categoricalEquivalence_sheavesOfSpace_localModel_iff_hypercomplete`: `bifibrantNerve M`
     is categorically equivalent to the unhypercompleted `∞`-topos `Shv(Y)` if and only if `Shv(Y)`
     is already hypercomplete (`hypercompletion (sheavesOfSpace Y spaces.{u}) = ⊤`).

3. **Separation between `Shv(X)` and `Shv(X)^∧`, and advantages before hypercompletion**:
   - `not_exists_categoricalEquivalence_sheavesOfSpace_localModel_of_ne_top`: whenever `Shv(Y)` is
     not hypercomplete, no categorical equivalence `bifibrantNerve M ⟶ sheavesOfSpace Y spaces.{u}`
     exists.
   - `topologicalLocalModel_vs_sheaves_coherent_sequences`: on the coherent space
     `X = ThreePointSpace.Sequences` of HTT Counterexample 6.5.4.5, `bifibrantNerve M` models
     `Shv(X)^∧` and is not equivalent to `Shv(X)`; global sections commutes with small filtered
     colimits on `Shv(X)` (HTT Corollary 7.3.5.4) but fails to do so on `Shv(X)^∧`, where only
     initial objects are compact (HTT Counterexample 6.5.4.5).
   - `topologicalLocalModel_vs_sheaves_hilbertCube_properBaseChange`: on the Hilbert cube
     `Q = HilbertCubeU` of HTT Counterexample 6.5.4.2, `bifibrantNerve M` models `Shv(Q)^∧` and is
     not equivalent to `Shv(Q)`; proper base change along `{0} ↪ [0, 1]` for `Q × [0, 1] ⟶ [0, 1]`
     holds on `Shv(-)` (HTT Corollary 7.3.1.18) and fails on `Shv(-)^∧` (HTT Counterexample
     6.5.4.2).
-/

public section

open CategoryTheory HomotopicalAlgebra Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories
open HigherToposTheory.LocalModelStructure
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Isomorphism invariance of hypercompletion -/

section HypercompletionIso

variable {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]

private theorem isEffectiveEpimorphism_map_of_iso (φ : A ≅ B) {a b : A _⦋0⦌} (f : Edge a b)
    (hf : IsEffectiveEpimorphism f) : IsEffectiveEpimorphism (f.map φ.hom) :=
  hf.map_of_isLeftExact
    (isLeftExact_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (SSet.categoricalEquivalences.of_isIso φ.hom)))
    (fun q hq ↦
      (isColimitDiagram_comp_iff_of_categoricalEquivalences
        (SSet.categoricalEquivalences.of_isIso φ.hom) q).2 hq)

private theorem isEffectiveEpimorphism_iff_of_edge_eq {C : SSet.{u}} [C.Quasicategory]
    {a b a' b' : C _⦋0⦌} {f : Edge a b} {g : Edge a' b'} (h : f.edge = g.edge) :
    IsEffectiveEpimorphism f ↔ IsEffectiveEpimorphism g := by
  obtain rfl : a = a' := f.src_eq.symm.trans (h ▸ g.src_eq)
  obtain rfl : b = b' := f.tgt_eq.symm.trans (h ▸ g.tgt_eq)
  obtain rfl : f = g := Edge.ext h
  rfl

/-- Effective epimorphisms are preserved and reflected by any isomorphism of quasicategories. -/
theorem isEffectiveEpimorphism_map_iso_iff (φ : A ≅ B) {a b : A _⦋0⦌} (f : Edge a b) :
    IsEffectiveEpimorphism (f.map φ.hom) ↔ IsEffectiveEpimorphism f := by
  refine ⟨fun h ↦ ?_, isEffectiveEpimorphism_map_of_iso φ f⟩
  have hinv := isEffectiveEpimorphism_map_of_iso φ.symm (f.map φ.hom) h
  have hedge : ((f.map φ.hom).map φ.inv).edge = f.edge :=
    ConcreteCategory.congr_hom (congr_app φ.hom_inv_id (op ⦋1⦌)) f.edge
  exact (isEffectiveEpimorphism_iff_of_edge_eq hedge).1 hinv

/-- For every `n : WithBot (WithTop ℕ)` (including `n = ⊤`), `n`-connectivity is preserved and
reflected by any isomorphism of quasicategories. -/
theorem isNConnective_map_iso_iff (φ : A ≅ B) {a b : A _⦋0⦌} (f : Edge a b)
    (n : WithBot (WithTop ℕ)) :
    IsNConnective n (f.map φ.hom) ↔ IsNConnective n f := by
  cases n with
  | bot => rfl
  | coe n =>
    exact and_congr (isEffectiveEpimorphism_map_iso_iff φ f)
      (forall₂_congr fun k _ ↦
        (hasTrivialHomotopyGroup_overcategoryVertex_map_iff
          (trivialKanFibrations.of_isIso φ.hom) f k).symm)

/-- An isomorphism `φ : A ≅ B` of quasicategories preserves and reflects `∞`-connective edges. -/
theorem mem_infinityConnectiveEdges_comp_iso_iff (φ : A ≅ B) (f : (Δ[1] : SSet.{u}) ⟶ A) :
    f ≫ φ.hom ∈ infinityConnectiveEdges B ↔ f ∈ infinityConnectiveEdges A := by
  change IsNConnective ⊤ (Edge.mk' (SSet.yonedaEquiv (f ≫ φ.hom))) ↔
    IsNConnective ⊤ (Edge.mk' (SSet.yonedaEquiv f))
  have hedge : (Edge.mk' (SSet.yonedaEquiv (f ≫ φ.hom))).edge =
      ((Edge.mk' (SSet.yonedaEquiv f)).map φ.hom).edge := by
    change SSet.yonedaEquiv (f ≫ φ.hom) = φ.hom.app (op ⦋1⦌) (SSet.yonedaEquiv f)
    exact SSet.yonedaEquiv_comp f φ.hom
  exact (isNConnective_iff_of_edge_eq hedge ⊤).trans
    (isNConnective_map_iso_iff φ (Edge.mk' (SSet.yonedaEquiv f)) ⊤)

/-- Under an isomorphism `φ : A ≅ B` of quasicategories, `hypercompletion A` is literally the
preimage of `hypercompletion B` along `φ.hom`. -/
theorem hypercompletion_eq_preimage_of_iso (φ : A ≅ B) :
    hypercompletion A = (hypercompletion B).preimage φ.hom := by
  ext d x
  simp only [Subcomplex.preimage_obj, Set.mem_preimage, hypercompletion, mem_fullSubcategory_obj]
  refine forall_congr' fun v ↦ ?_
  rw [← NatTrans.naturality_apply]
  change LocalEquivalences.IsLocal (infinityConnectiveEdges A) (A.map v.op x) ↔
    LocalEquivalences.IsLocal (infinityConnectiveEdges B) (φ.hom.app (op ⦋0⦌) (A.map v.op x))
  constructor
  · intro hx g hg
    have hginv : g ≫ φ.inv ∈ infinityConnectiveEdges A :=
      (mem_infinityConnectiveEdges_comp_iso_iff φ.symm g).2 hg
    have heq : (g ≫ φ.inv) ≫ φ.hom = g := by rw [Category.assoc, φ.inv_hom_id, Category.comp_id]
    rw [← heq]
    exact (isEquivalenceEdge_representedEdge_iff_of_iso φ (A.map v.op x) (g ≫ φ.inv)).2
      (hx (g ≫ φ.inv) hginv)
  · intro hx f hf
    exact (isEquivalenceEdge_representedEdge_iff_of_iso φ (A.map v.op x) f).1
      (hx (f ≫ φ.hom) ((mem_infinityConnectiveEdges_comp_iso_iff φ f).2 hf))

/-- **Isomorphism invariance of hypercompletion.** An isomorphism `φ : A ≅ B` of quasicategories
restricts to a canonical simplicial isomorphism `(hypercompletion A : SSet.{u}) ≅
(hypercompletion B : SSet.{u})`. -/
@[expose]
def hypercompletionIso (φ : A ≅ B) :
    (hypercompletion A : SSet.{u}) ≅ (hypercompletion B : SSet.{u}) where
  hom := Subcomplex.lift ((hypercompletion A).ι ≫ φ.hom) (by
    rintro d _ ⟨x, rfl⟩
    have hx : x.val ∈ ((hypercompletion B).preimage φ.hom).obj d :=
      (hypercompletion_eq_preimage_of_iso φ) ▸ x.property
    exact hx)
  inv := Subcomplex.lift ((hypercompletion B).ι ≫ φ.inv) (by
    rintro d _ ⟨y, rfl⟩
    have hy : y.val ∈ ((hypercompletion A).preimage φ.inv).obj d :=
      (hypercompletion_eq_preimage_of_iso φ.symm) ▸ y.property
    exact hy)
  hom_inv_id := by
    rw [← cancel_mono (hypercompletion A).ι, Category.assoc, Subcomplex.lift_ι,
      ← Category.assoc, Subcomplex.lift_ι, Category.assoc, φ.hom_inv_id, Category.comp_id,
      Category.id_comp]
  inv_hom_id := by
    rw [← cancel_mono (hypercompletion B).ι, Category.assoc, Subcomplex.lift_ι,
      ← Category.assoc, Subcomplex.lift_ι, Category.assoc, φ.inv_hom_id, Category.comp_id,
      Category.id_comp]

/-- The isomorphism `hypercompletionIso φ` commutes with the hypercompletion inclusions. -/
@[reassoc (attr := simp)]
theorem hypercompletionIso_hom_ι (φ : A ≅ B) :
    (hypercompletionIso φ).hom ≫ (hypercompletion B).ι = (hypercompletion A).ι ≫ φ.hom := by
  dsimp only [hypercompletionIso]
  exact Subcomplex.lift_ι _ _

/-- The inverse isomorphism `(hypercompletionIso φ).inv` commutes with the hypercompletion
inclusions. -/
@[reassoc (attr := simp)]
theorem hypercompletionIso_inv_ι (φ : A ≅ B) :
    (hypercompletionIso φ).inv ≫ (hypercompletion A).ι = (hypercompletion B).ι ≫ φ.inv := by
  dsimp only [hypercompletionIso]
  exact Subcomplex.lift_ι _ _

/-- Hypercompleteness (`hypercompletion = ⊤`) is invariant under isomorphisms of quasicategories. -/
theorem hypercompletion_eq_top_iff_of_iso (φ : A ≅ B) :
    hypercompletion A = ⊤ ↔ hypercompletion B = ⊤ := by
  rw [hypercompletion_eq_preimage_of_iso φ]
  constructor
  · intro h
    refine le_antisymm le_top fun d y _ ↦ ?_
    have hmem : φ.inv.app d y ∈ ((hypercompletion B).preimage φ.hom).obj d := by
      rw [h]; trivial
    simpa only [Subcomplex.preimage_obj, Set.mem_preimage, ← NatTrans.comp_app_apply,
      φ.inv_hom_id, NatTrans.id_app, types_id_apply] using hmem
  · intro h
    refine le_antisymm le_top fun d x _ ↦ ?_
    change φ.hom.app d x ∈ (hypercompletion B).obj d
    rw [h]; trivial

end HypercompletionIso

/-! ### Section 2: Brown–Joyal–Jardine local model structure on a topological space models `Shv(X)^∧` -/

section TopologicalLocalModel

attribute [local instance] diagramSimplicialEnrichment kanQuillenModelCategory

variable {X : Type u} [TopologicalSpace X]

/-- **HTT Remark 6.5.0.1 (site-to-space hypercompletion bridge).** For any topological space
`X : Type u` and any homeomorphism `e : Y ≃ₜ X` with `Y : Type (u + 1)`, the canonical isomorphism
`sheavesOnSiteIsoSheavesOfSpace e` (HTT Remark 7.3.3.3) restricts to a canonical simplicial
isomorphism `Shv(N(Opens X))^∧ ≅ Shv(Y)^∧`. -/
@[expose]
def hypercompletionSheavesOnSiteIsoSheavesOfSpace {Y : Type (u + 1)} [TopologicalSpace Y]
    (e : Y ≃ₜ X) :
    (hypercompletion
        (SiteSheaves.sheavesOnSite (openGrothendieckTopology X) : SSet.{u + 1}) : SSet.{u + 1}) ≅
      (hypercompletion (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) : SSet.{u + 1}) :=
  let : (SiteSheaves.sheavesOnSite (openGrothendieckTopology X) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  hypercompletionIso (sheavesOnSiteIsoSheavesOfSpace e)

/-- `hypercompletionSheavesOnSiteIsoSheavesOfSpace e` commutes with the hypercompletion inclusions
and `sheavesOnSiteIsoSheavesOfSpace e`. -/
@[reassoc (attr := simp)]
theorem hypercompletionSheavesOnSiteIsoSheavesOfSpace_hom_ι {Y : Type (u + 1)} [TopologicalSpace Y]
    (e : Y ≃ₜ X) :
    (hypercompletionSheavesOnSiteIsoSheavesOfSpace e).hom ≫
        (hypercompletion (sheavesOfSpace Y spaces.{u} : SSet.{u + 1})).ι =
      (hypercompletion (SiteSheaves.sheavesOnSite (openGrothendieckTopology X) : SSet.{u + 1})).ι ≫
        (sheavesOnSiteIsoSheavesOfSpace e).hom :=
  let : (SiteSheaves.sheavesOnSite (openGrothendieckTopology X) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  hypercompletionIso_hom_ι (sheavesOnSiteIsoSheavesOfSpace e)

/-- The inverse `(hypercompletionSheavesOnSiteIsoSheavesOfSpace e).inv` commutes with the
hypercompletion inclusions and `(sheavesOnSiteIsoSheavesOfSpace e).inv`. -/
@[reassoc (attr := simp)]
theorem hypercompletionSheavesOnSiteIsoSheavesOfSpace_inv_ι {Y : Type (u + 1)} [TopologicalSpace Y]
    (e : Y ≃ₜ X) :
    (hypercompletionSheavesOnSiteIsoSheavesOfSpace e).inv ≫
        (hypercompletion (SiteSheaves.sheavesOnSite (openGrothendieckTopology X) : SSet.{u + 1})).ι =
      (hypercompletion (sheavesOfSpace Y spaces.{u} : SSet.{u + 1})).ι ≫
        (sheavesOnSiteIsoSheavesOfSpace e).inv :=
  let : (SiteSheaves.sheavesOnSite (openGrothendieckTopology X) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  hypercompletionIso_inv_ι (sheavesOnSiteIsoSheavesOfSpace e)

/-- Canonical `ULift` specialization of `hypercompletionSheavesOnSiteIsoSheavesOfSpace`:
`Shv(N(Opens X))^∧ ≅ Shv(ULift X)^∧`. -/
@[expose]
def hypercompletionSheavesOnSiteIsoSheavesOfSpaceULift (X : Type u) [TopologicalSpace X] :
    (hypercompletion
        (SiteSheaves.sheavesOnSite (openGrothendieckTopology X) : SSet.{u + 1}) : SSet.{u + 1}) ≅
      (hypercompletion (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) :
        SSet.{u + 1}) :=
  hypercompletionSheavesOnSiteIsoSheavesOfSpace (Homeomorph.ulift.{u + 1, u} (X := X))

/-- **HTT Remark 6.5.0.1 (compatible comparison with `Shv(Y)^∧`).** For any topological space
`X : Type u`, homeomorphism `e : Y ≃ₜ X` (`Y : Type (u + 1)`), local model structure `M`, and
injective model structure `I` on `(Opens X)ᵒᵖ ⥤ SSet.{u}`, there is a categorical equivalence
`F : bifibrantNerve M ⟶ Shv(Y)^∧` compatible with the inclusions into presheaves along
`injectivePresheafComparison` and `presheavesOpensIso e`. -/
theorem exists_categoricalEquivalence_hypercompletion_sheavesOfSpace_localModel_compat
    {Y : Type (u + 1)} [TopologicalSpace Y] (e : Y ≃ₜ X)
    (M I : ModelCategory ((Opens X)ᵒᵖ ⥤ SSet.{u}))
    (hMcof : letI := M; cofibrations ((Opens X)ᵒᵖ ⥤ SSet.{u}) =
      injectiveCofibrations (Opens X)ᵒᵖ SSet.{u})
    (hMw : letI := M; weakEquivalences ((Opens X)ᵒᵖ ⥤ SSet.{u}) =
      localEquivalences (Opens.grothendieckTopology X))
    (hIcof : letI := I; cofibrations ((Opens X)ᵒᵖ ⥤ SSet.{u}) =
      injectiveCofibrations (Opens X)ᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences ((Opens X)ᵒᵖ ⥤ SSet.{u}) =
      diagramWeakEquivalences (Opens X)ᵒᵖ SSet.{u}) :
    ∃ F : bifibrantNerve M ⟶
        (hypercompletion (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) : SSet.{u + 1}),
      F ≫ (hypercompletion _).ι ≫ (sheavesOfSpace Y spaces.{u}).ι =
          bifibrantNerveInclusion (Opens.grothendieckTopology X) M I hMcof hMw hIcof hIw ≫
            injectivePresheafComparison (Opens X) I hIcof hIw ≫ (presheavesOpensIso e).hom ∧
        SSet.categoricalEquivalences F := by
  have h0 : ∃ F₀ : bifibrantNerve M ⟶
      (hypercompletion
          (SiteSheaves.sheavesOnSite (openGrothendieckTopology X) : SSet.{u + 1}) : SSet.{u + 1}),
      F₀ ≫ (hypercompletion _).ι ≫ (SiteSheaves.sheavesOnSite (openGrothendieckTopology X)).ι =
          bifibrantNerveInclusion (Opens.grothendieckTopology X) M I hMcof hMw hIcof hIw ≫
            injectivePresheafComparison (Opens X) I hIcof hIw ∧
        SSet.categoricalEquivalences F₀ :=
    exists_categoricalEquivalence_hypercompletion_localModel_unconditional
      (Opens.grothendieckTopology X) M I hMcof hMw hIcof hIw
  obtain ⟨F₀, hF₀compat, hF₀equiv⟩ := h0
  refine ⟨F₀ ≫ (hypercompletionSheavesOnSiteIsoSheavesOfSpace e).hom, ?_, ?_⟩
  · rw [Category.assoc, hypercompletionSheavesOnSiteIsoSheavesOfSpace_hom_ι_assoc,
      sheavesOnSiteIsoSheavesOfSpace_hom_ι, ← Category.assoc, ← Category.assoc,
      Category.assoc F₀, hF₀compat, Category.assoc]
  · exact SSet.categoricalEquivalences.comp_mem _ _ hF₀equiv
      (SSet.categoricalEquivalences.of_isIso
        (hypercompletionSheavesOnSiteIsoSheavesOfSpace e).hom)

/-- **HTT Remark 6.5.0.1 (equivalence for any local model structure `M` on `Opens X`).**
For any topological space `X : Type u`, homeomorphism `e : Y ≃ₜ X` (`Y : Type (u + 1)`), and local
model structure `M` on `(Opens X)ᵒᵖ ⥤ SSet.{u}`, the coherent nerve `bifibrantNerve M` of
bifibrant simplicial presheaves is categorically equivalent to `Shv(Y)^∧`. -/
theorem exists_categoricalEquivalence_hypercompletion_sheavesOfSpace_localModel
    {Y : Type (u + 1)} [TopologicalSpace Y] (e : Y ≃ₜ X)
    (M : ModelCategory ((Opens X)ᵒᵖ ⥤ SSet.{u}))
    (hMcof : letI := M; cofibrations ((Opens X)ᵒᵖ ⥤ SSet.{u}) =
      injectiveCofibrations (Opens X)ᵒᵖ SSet.{u})
    (hMw : letI := M; weakEquivalences ((Opens X)ᵒᵖ ⥤ SSet.{u}) =
      localEquivalences (Opens.grothendieckTopology X)) :
    ∃ F : bifibrantNerve M ⟶
        (hypercompletion (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) : SSet.{u + 1}),
      SSet.categoricalEquivalences F := by
  have h0 : ∃ F₀ : bifibrantNerve M ⟶
      (hypercompletion
          (SiteSheaves.sheavesOnSite (openGrothendieckTopology X) : SSet.{u + 1}) : SSet.{u + 1}),
      SSet.categoricalEquivalences F₀ :=
    exists_categoricalEquivalence_hypercompletion_localModel_of_site
      (Opens.grothendieckTopology X) M hMcof hMw
  obtain ⟨F₀, hF₀⟩ := h0
  exact ⟨F₀ ≫ (hypercompletionSheavesOnSiteIsoSheavesOfSpace e).hom,
    SSet.categoricalEquivalences.comp_mem _ _ hF₀
      (SSet.categoricalEquivalences.of_isIso
        (hypercompletionSheavesOnSiteIsoSheavesOfSpace e).hom)⟩

/-- **HTT Remark 6.5.0.1 (main theorem).** For every topological space `X : Type u` and every
homeomorphism `e : Y ≃ₜ X` (`Y : Type (u + 1)`), the category `(Opens X)ᵒᵖ ⥤ SSet.{u}` of
simplicial presheaves on `X` carries the Brown–Joyal–Jardine local model structure `M` (injective
cofibrations and local equivalences for `Opens.grothendieckTopology X`, left proper, combinatorial,
and simplicial), whose coherent nerve `bifibrantNerve M` of bifibrant objects is categorically
equivalent to the hypercomplete `∞`-topos `Shv(Y)^∧`, and is in particular a hypercomplete
`∞`-topos. -/
theorem exists_topologicalLocalModelStructure_hypercompletion
    {Y : Type (u + 1)} [TopologicalSpace Y] (e : Y ≃ₜ X) :
    letI : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
    letI := diagramSimplicialEnrichment (Opens X)ᵒᵖ
    ∃ M : ModelCategory ((Opens X)ᵒᵖ ⥤ SSet.{u}),
      (letI := M; cofibrations ((Opens X)ᵒᵖ ⥤ SSet.{u}) =
        injectiveCofibrations (Opens X)ᵒᵖ SSet.{u}) ∧
      (letI := M; weakEquivalences ((Opens X)ᵒᵖ ⥤ SSet.{u}) =
        localEquivalences (Opens.grothendieckTopology X)) ∧
      (letI := M; IsLeftProper ((Opens X)ᵒᵖ ⥤ SSet.{u})) ∧
      (letI := M; IsCombinatorialModelCategory.{u} ((Opens X)ᵒᵖ ⥤ SSet.{u})) ∧
      (letI := M; IsSimplicialModelCategory.{u} ((Opens X)ᵒᵖ ⥤ SSet.{u})) ∧
      (∃ F : bifibrantNerve M ⟶
          (hypercompletion (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) : SSet.{u + 1}),
        SSet.categoricalEquivalences F) ∧
      IsInfinityTopos.{u, u + 1} (bifibrantNerve M) ∧
      hypercompletion (bifibrantNerve M) = ⊤ := by
  obtain ⟨M, hMcof, hMw, hLP, hComb, hSimp, -, hTopos, hHyp⟩ :=
    exists_localModelStructure_hypercompletion (Opens.grothendieckTopology X)
  exact ⟨M, hMcof, hMw, hLP, hComb, hSimp,
    exists_categoricalEquivalence_hypercompletion_sheavesOfSpace_localModel e M hMcof hMw,
    hTopos, hHyp⟩

/-- **HTT Remark 6.5.0.1 (`ULift` specialization).** Canonical instantiation of
`exists_topologicalLocalModelStructure_hypercompletion` at `Y = ULift.{u + 1} X`. -/
theorem exists_topologicalLocalModelStructure_hypercompletion_ulift (X : Type u)
    [TopologicalSpace X] :
    letI : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
    letI := diagramSimplicialEnrichment (Opens X)ᵒᵖ
    ∃ M : ModelCategory ((Opens X)ᵒᵖ ⥤ SSet.{u}),
      (letI := M; cofibrations ((Opens X)ᵒᵖ ⥤ SSet.{u}) =
        injectiveCofibrations (Opens X)ᵒᵖ SSet.{u}) ∧
      (letI := M; weakEquivalences ((Opens X)ᵒᵖ ⥤ SSet.{u}) =
        localEquivalences (Opens.grothendieckTopology X)) ∧
      (letI := M; IsLeftProper ((Opens X)ᵒᵖ ⥤ SSet.{u})) ∧
      (letI := M; IsCombinatorialModelCategory.{u} ((Opens X)ᵒᵖ ⥤ SSet.{u})) ∧
      (letI := M; IsSimplicialModelCategory.{u} ((Opens X)ᵒᵖ ⥤ SSet.{u})) ∧
      (∃ F : bifibrantNerve M ⟶
          (hypercompletion (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) :
            SSet.{u + 1}),
        SSet.categoricalEquivalences F) ∧
      IsInfinityTopos.{u, u + 1} (bifibrantNerve M) ∧
      hypercompletion (bifibrantNerve M) = ⊤ :=
  exists_topologicalLocalModelStructure_hypercompletion (Homeomorph.ulift.{u + 1, u} (X := X))

/-- **Exact criterion for when the local model structure models `Shv(Y)` itself.**
For any topological space `X : Type u`, homeomorphism `e : Y ≃ₜ X` (`Y : Type (u + 1)`), and local
model structure `M` on `(Opens X)ᵒᵖ ⥤ SSet.{u}`, `bifibrantNerve M` is categorically equivalent to
the unhypercompleted `∞`-topos `Shv(Y)` if and only if `Shv(Y)` is hypercomplete. -/
theorem exists_categoricalEquivalence_sheavesOfSpace_localModel_iff_hypercomplete
    {Y : Type (u + 1)} [TopologicalSpace Y] (e : Y ≃ₜ X)
    (M : ModelCategory ((Opens X)ᵒᵖ ⥤ SSet.{u}))
    (hMcof : letI := M; cofibrations ((Opens X)ᵒᵖ ⥤ SSet.{u}) =
      injectiveCofibrations (Opens X)ᵒᵖ SSet.{u})
    (hMw : letI := M; weakEquivalences ((Opens X)ᵒᵖ ⥤ SSet.{u}) =
      localEquivalences (Opens.grothendieckTopology X)) :
    (∃ F : bifibrantNerve M ⟶ (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}),
      SSet.categoricalEquivalences F) ↔
      hypercompletion (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) = ⊤ := by
  have : Small.{u} Y := small_of_injective e.injective
  have : (bifibrantNerve M).Quasicategory :=
    bifibrantNerve_localModel_quasicategory (Opens.grothendieckTopology X) M hMcof hMw
  constructor
  · rintro ⟨F, hF⟩
    obtain ⟨G, hFG, hGF⟩ := (categoricalEquivalences_iff_exists_inverse F).1 hF
    have hG : SSet.categoricalEquivalences G :=
      (categoricalEquivalences_iff_exists_inverse G).2 ⟨F, hGF, hFG⟩
    exact hypercompletion_eq_top_of_categoricalEquivalences hG
      (isInfinityTopos_bifibrantNerve_localModel (Opens.grothendieckTopology X) M hMcof hMw)
      (hypercompletion_bifibrantNerve_localModel_eq_top (Opens.grothendieckTopology X) M hMcof hMw)
  · intro htop
    obtain ⟨F, hF⟩ :=
      exists_categoricalEquivalence_hypercompletion_sheavesOfSpace_localModel e M hMcof hMw
    have : IsIso (hypercompletionInclusion (sheavesOfSpace Y spaces.{u} : SSet.{u + 1})) := by
      rw [isIso_hypercompletionInclusion_iff]
      exact hypercompletion_eq_top_iff.1 htop
    exact ⟨F ≫ hypercompletionInclusion _,
      SSet.categoricalEquivalences.comp_mem _ _ hF (SSet.categoricalEquivalences.of_isIso _)⟩

/-- Whenever `Shv(Y)` is not hypercomplete, the Brown–Joyal–Jardine local model structure on
`(Opens X)ᵒᵖ ⥤ SSet.{u}` models `Shv(Y)^∧` and is **not** categorically equivalent to `Shv(Y)`. -/
theorem not_exists_categoricalEquivalence_sheavesOfSpace_localModel_of_ne_top
    {Y : Type (u + 1)} [TopologicalSpace Y] (e : Y ≃ₜ X)
    (hne : hypercompletion (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) ≠ ⊤)
    (M : ModelCategory ((Opens X)ᵒᵖ ⥤ SSet.{u}))
    (hMcof : letI := M; cofibrations ((Opens X)ᵒᵖ ⥤ SSet.{u}) =
      injectiveCofibrations (Opens X)ᵒᵖ SSet.{u})
    (hMw : letI := M; weakEquivalences ((Opens X)ᵒᵖ ⥤ SSet.{u}) =
      localEquivalences (Opens.grothendieckTopology X)) :
    ¬ ∃ F : bifibrantNerve M ⟶ (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}),
      SSet.categoricalEquivalences F :=
  fun h ↦ hne
    ((exists_categoricalEquivalence_sheavesOfSpace_localModel_iff_hypercomplete e M hMcof hMw).1 h)

end TopologicalLocalModel

/-! ### Section 3: Separation witnesses and advantages of `Shv(X)` over `Shv(X)^∧` -/

section SeparationWitnesses

attribute [local instance] diagramSimplicialEnrichment kanQuillenModelCategory

/-- **HTT Remark 6.5.0.1 (coherent-space separation witness, §6.5.4 & §7.3.5).**
On the coherent space `X = ThreePointSpace.Sequences.{u}` of HTT Counterexample 6.5.4.5:
1. For every Brown–Joyal–Jardine local model structure `M` on `(Opens X)ᵒᵖ ⥤ SSet.{u}`,
   `bifibrantNerve M` is categorically equivalent to `Shv(X)^∧` and **not** categorically equivalent
   to `Shv(X)`.
2. The global sections functor `Γ : Shv(X) ⟶ 𝒮` commutes with small filtered colimits (HTT
   Corollary 7.3.5.4), whereas `Γ : Shv(X)^∧ ⟶ 𝒮` does **not** commute with small filtered
   colimits, and the compact objects of `Shv(X)^∧` are precisely its initial objects (HTT
   Counterexample 6.5.4.5). -/
theorem topologicalLocalModel_vs_sheaves_coherent_sequences
    (M : ModelCategory ((Opens ThreePointSpace.Sequences.{u})ᵒᵖ ⥤ SSet.{u}))
    (hMcof : letI := M; cofibrations ((Opens ThreePointSpace.Sequences.{u})ᵒᵖ ⥤ SSet.{u}) =
      injectiveCofibrations (Opens ThreePointSpace.Sequences.{u})ᵒᵖ SSet.{u})
    (hMw : letI := M; weakEquivalences ((Opens ThreePointSpace.Sequences.{u})ᵒᵖ ⥤ SSet.{u}) =
      localEquivalences (Opens.grothendieckTopology ThreePointSpace.Sequences.{u})) :
    (∃ F : bifibrantNerve M ⟶
        (hypercompletion
            (sheavesOfSpace (ULift.{u + 1} ThreePointSpace.Sequences.{u}) spaces.{u} :
              SSet.{u + 1}) : SSet.{u + 1}),
      SSet.categoricalEquivalences F) ∧
    (¬ ∃ F : bifibrantNerve M ⟶
        (sheavesOfSpace (ULift.{u + 1} ThreePointSpace.Sequences.{u}) spaces.{u} : SSet.{u + 1}),
      SSet.categoricalEquivalences F) ∧
    IsSmallKappaContinuous.{u + 1, u, u}
      (sheafGlobalSections (ULift.{u + 1} ThreePointSpace.Sequences.{u}) spaces.{u})
      Cardinal.aleph0 ∧
    (¬ IsSmallKappaContinuous.{u + 1, u, u}
      (hypercompletionInclusion
          (sheavesOfSpace (ULift.{u + 1} ThreePointSpace.Sequences.{u}) spaces.{u}).toSSet ≫
        sheafGlobalSections _ spaces.{u})
      Cardinal.aleph0) ∧
    (∀ K : (hypercompletion
          (sheavesOfSpace (ULift.{u + 1} ThreePointSpace.Sequences.{u}) spaces.{u}).toSSet).toSSet
        _⦋0⦌,
      IsCompactObject.{u + 1, u} K ↔ IsInitial _ K) :=
  ⟨exists_categoricalEquivalence_hypercompletion_sheavesOfSpace_localModel
      (Homeomorph.ulift.{u + 1, u}) M hMcof hMw,
    not_exists_categoricalEquivalence_sheavesOfSpace_localModel_of_ne_top
      (Homeomorph.ulift.{u + 1, u}) hypercompletion_sheavesOfSpace_sequences_ne_top.{u} M hMcof hMw,
    isSmallKappaContinuous_sheafGlobalSections_ulift ThreePointSpace.Sequences.{u},
    not_isSmallKappaContinuous_hypercompletion_sequences.{u},
    fun _ ↦ isCompactObject_hypercompletion_sequences_iff.{u}⟩

/-- **HTT Remark 6.5.0.1 (proper base change separation witness, §6.5.4 & §7.3.1).**
On the Hilbert cube `Q = HilbertCubeU.{u}` of HTT Counterexample 6.5.4.2:
1. For every Brown–Joyal–Jardine local model structure `M` on `(Opens Q)ᵒᵖ ⥤ SSet.{u}`,
   `bifibrantNerve M` is categorically equivalent to `Shv(Q)^∧` and **not** categorically equivalent
   to `Shv(Q)`.
2. For the proper projection `Q × [0, 1] ⟶ [0, 1]` and closed inclusion `{0} ↪ [0, 1]`, the
   proper base change square of direct images **is** left adjointable on `Shv(-)` (HTT Corollary
   7.3.1.18), whereas the corresponding square on `Shv(-)^∧` is **not** left adjointable (HTT
   Counterexample 6.5.4.2). -/
theorem topologicalLocalModel_vs_sheaves_hilbertCube_properBaseChange
    (M : ModelCategory ((Opens HilbertCubeU.{u})ᵒᵖ ⥤ SSet.{u}))
    (hMcof : letI := M; cofibrations ((Opens HilbertCubeU.{u})ᵒᵖ ⥤ SSet.{u}) =
      injectiveCofibrations (Opens HilbertCubeU.{u})ᵒᵖ SSet.{u})
    (hMw : letI := M; weakEquivalences ((Opens HilbertCubeU.{u})ᵒᵖ ⥤ SSet.{u}) =
      localEquivalences (Opens.grothendieckTopology HilbertCubeU.{u})) :
    (∃ F : bifibrantNerve M ⟶
        (hypercompletion
            (sheavesOfSpace (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u} : SSet.{u + 1}) :
          SSet.{u + 1}),
      SSet.categoricalEquivalences F) ∧
    (¬ ∃ F : bifibrantNerve M ⟶
        (sheavesOfSpace (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u} : SSet.{u + 1}),
      SSet.categoricalEquivalences F) ∧
    IsLeftAdjointableSquare (strictSquareIso (sheafDirectImage_square
      (p := uliftContinuousMap.{u, u + 1} properBaseChangeProj.{u})
      (i := uliftContinuousMap.{u, u + 1} properBaseChangeZeroIncl.{u})
      (p' := uliftContinuousMap.{u, u + 1} properBaseChangeFiberProj.{u})
      (i' := uliftContinuousMap.{u, u + 1} properBaseChangeFiberIncl.{u})
      spaces.{u} (fun _ ↦ rfl))) ∧
    ¬ IsLeftAdjointableSquare (strictSquareIso hypercompleteProperBaseChange_square.{u}) :=
  ⟨exists_categoricalEquivalence_hypercompletion_sheavesOfSpace_localModel
      (Homeomorph.ulift.{u + 1, u}) M hMcof hMw,
    not_exists_categoricalEquivalence_sheavesOfSpace_localModel_of_ne_top
      (Homeomorph.ulift.{u + 1, u}) hypercompletion_sheavesOfSpace_hilbertCube_ne_top.{u} M
      hMcof hMw,
    isLeftAdjointableSquare_nonHypercomplete_properBaseChange.{u},
    not_isLeftAdjointableSquare_hypercompletion_sheafDirectImage.{u}⟩

end SeparationWitnesses

end

end HigherToposTheory
