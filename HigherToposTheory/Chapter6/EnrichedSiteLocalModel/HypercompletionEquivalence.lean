module

public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
public import HigherToposTheory.Chapter1.SimplicialModelMappingComponents
public import HigherToposTheory.Chapter6.EnrichedSiteLocalModel.ArbitraryBaseTransfer
public import HigherToposTheory.Chapter6.EnrichedSiteLocalModel.LocalClassIdentification
public import HigherToposTheory.Chapter6.LocalModelStructure.ConnectivityComparison

import HigherToposTheory.Chapter1.KanModelStructure

/-!
# Enriched local model structure presents hypercomplete sheaves (HTT Remark 6.5.2.15)

[HTT Remark 6.5.2.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=689)
(IAS April 9, 2017, printed p. 671 / PDF p. 689): Proposition 6.5.2.14 holds when the small
ordinary category `C` is replaced by an arbitrary small simplicial category `T` equipped with a
Grothendieck topology `τ` on its homotopy category `ComponentCategory.{u} T`.

## Attribution

The mathematical architecture of this complete proof assembles the four steps of `@Yonoha`'s
route on Hub `#4085`:
- `@Yonoha`, [Hub `#4085#issuecomment-8164007239`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4085#issuecomment-8164007239)
  (Step 1: unrestricted enriched prestack comparison `Θ` in `PrestackComparison.lean`;
  Step 2: enriched nerve topology `enrichedNerveTopology`, `∞`-connectivity `hconn`, covering
  sieves `hT`, and sheaf restriction `hS` in `LocalClassIdentification.lean`;
  Step 3: local enriched SM7 and `W`-local bifibrant nerve identification in
  `LocalFibrantLocality.lean`;
  Step 4: arbitrary-base transfer via Bergner fibrant replacement in `ArbitraryBaseTransfer.lean`).
- `@Yonoha`, [Hub `#4085#issuecomment-8037664104`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4085#issuecomment-8037664104)
  (Dwyer–Kan invariance and topology transport).
- `@Yonoha`, [Hub `#4085#issuecomment-8044155732`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4085#issuecomment-8044155732)
  (Quillen-functor caution for `degreeZeroRestriction`).

## Main results

1. **Unconditional saturation of local weak equivalences (`h_inv`)**:
   - `diagramLocalWeakEquivalence_of_forall_bifibrant_mapping`: a morphism between locally cofibrant
     enriched diagrams inducing weak homotopy equivalences on simplicial mapping spaces into every
     locally bifibrant diagram is a local weak equivalence (proved via
     `SimplicialTensorCotensor.mappingComponentsEquivHom`, Yoneda in `Ho(M)`, and
     `weakEquivalence_iff_localization_isIso`).
   - `mem_diagramLocalEquivalenceEdges_iff_forall_isLocal` and
     `mem_strictDiagramLocalEdges_iff_forall_isLocal`: an edge of the projective bifibrant nerve
     belongs to `W` if and only if every `W`-local vertex is local for it.
2. **Unconditional locally Kan hypercompletion equivalence**:
   - `mem_strictDiagramLocalEdges_iff_invertedBy_hypercompleteSheafification_unconditional`:
     exact identification of `strictDiagramLocalEdges T τ P` with the arrows inverted by
     hypercomplete sheafification `strictPrestackComparison T P ≫ a ≫ L`.
   - `exists_categoricalEquivalence_hypercompletion_enrichedLocalModel_of_projective` and
     `exists_categoricalEquivalence_hypercompletion_enrichedLocalModel`: for any locally Kan `T`,
     topology `τ`, and enriched local projective model structure `M`, the coherent nerve
     `diagramBifibrantNerve T M` is categorically equivalent to
     `hypercompletion (sheavesOnSite (enrichedNerveTopology T τ))`.
3. **Complete arbitrary-base HTT Remark 6.5.2.15**:
   - `exists_categoricalEquivalence_hypercompletion_arbitraryEnrichedSite`: for any small simplicial
     category `T` (not assumed locally Kan), topology `τ` on `ComponentCategory.{u} T`, and
     enriched local projective model structure `M`, there is a locally Kan Bergner fibrant
     replacement `r : T ⟶ T_fib` and a categorical equivalence
     `diagramBifibrantNerve T M ⟶ hypercompletion (sheavesOnSite (enrichedNerveTopology T_fib τ_fib))`.
   - `isInfinityTopos_diagramBifibrantNerve_localModel` and
     `hypercompletion_diagramBifibrantNerve_localModel_eq_top`: for every small simplicial category
     `T` and topology `τ`, `diagramBifibrantNerve T M` is a hypercomplete `∞`-topos.
   - `exists_enrichedLocalProjectiveModel_hypercompletion`: packages existence of the left-proper,
     combinatorial, simplicial enriched local projective model structure together with the
     hypercompletion equivalence and hypercomplete `∞`-topos conclusion.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.SimplicialComponents
open HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.HypercompletePresentation
open HigherToposTheory.JoyalBergner
open HigherToposTheory.LocalEquivalences
open HigherToposTheory.LocalModelStructure
open HigherToposTheory.SiteSheaves
open HigherToposTheory.StrictSimplicialDiagrams
open scoped Simplicial SimplicialSelfEnrichment SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.EnrichedSiteLocalModel

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] kanQuillenModelCategory

local notation "OpCat" => NativeCoherentOpposite.O

/-! ### Section 1: Discharging `h_inv` via simplicial Yoneda in `Ho(M)` -/

section Saturation

private theorem mappingVertexEquiv_pre_comp {C : Type*} [Category* C]
    [EnrichedOrdinaryCategory SSet.{u} C] (T : SimplicialTensorCotensor (C := C))
    {A B Z : C} (f : A ⟶ B) (x : (B ⟶[SSet.{u}] Z) _⦋0⦌) :
    T.mappingVertexEquiv A Z ((eHomWhiskerRight SSet.{u} f Z).app (op ⦋0⦌) x) =
      f ≫ T.mappingVertexEquiv B Z x := by
  let y : (A ⟶[SSet.{u}] Z) _⦋0⦌ := (eHomWhiskerRight SSet.{u} f Z).app (op ⦋0⦌) x
  rw [← Iso.cancel_iso_hom_left (T.tensorPointIso A)]
  apply ((T.tensorHom.adj A).homEquiv Δ[0] Z).injective
  have hnat : (T.tensorPointIso A).hom ≫ f ≫ T.mappingVertexEquiv B Z x =
      (T.tensor.map f).app Δ[0] ≫ (T.tensorPointIso B).hom ≫ T.mappingVertexEquiv B Z x := by
    rw [← cancel_epi (T.tensorPointIso A).inv, Iso.inv_hom_id_assoc,
      T.tensorPointIso_inv_naturality_assoc, Iso.inv_hom_id_assoc]
  rw [hnat, T.homEquiv_tensorPoint_of_mappingVertex A Z y]
  change SSet.yonedaEquiv.symm y =
    T.tensorHom.homEquiv ((T.tensor.map f).app Δ[0] ≫ (T.tensorPointIso B).hom ≫
      T.mappingVertexEquiv B Z x)
  rw [T.tensorHom.homEquiv_naturality_one]
  change SSet.yonedaEquiv.symm y =
    ((T.tensorHom.adj B).homEquiv Δ[0] Z
      ((T.tensorPointIso B).hom ≫ T.mappingVertexEquiv B Z x)) ≫ eHomWhiskerRight SSet.{u} f Z
  rw [T.homEquiv_tensorPoint_of_mappingVertex B Z x]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  exact congrArg ((eHomWhiskerRight SSet.{u} f Z).app (op ⦋0⦌))
    (Equiv.apply_symm_apply SSet.yonedaEquiv x).symm

/-- **Mapping-space detection of enriched local weak equivalences**: a morphism `f : a ⟶ b`
between locally cofibrant enriched diagrams that induces Kan weak homotopy equivalences on
simplicial mapping spaces into every locally bifibrant diagram `Z` is a local weak equivalence. -/
theorem diagramLocalWeakEquivalence_of_forall_bifibrant_mapping
    (T : SmallSimplicialCategory.{u})
    (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (M : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    (hMcof : letI := M
      cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.projectiveCofibrations)
    (hMw : letI := M
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        diagramLocalWeakEquivalences T τ)
    {a b : SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)} (f : a ⟶ b)
    (ha : letI := M; IsCofibrant a) (hb : letI := M; IsCofibrant b)
    (h : ∀ Z : SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ),
      (letI := M; IsCofibrant Z) → (letI := M; IsFibrant Z) →
      simplicialGeometricWeakEquivalences (eHomWhiskerRight SSet.{u} f Z)) :
    diagramLocalWeakEquivalences T τ f := by
  let _ : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) := M
  let T_D := simplicialDiagramTensorCotensor (EnrichedCat.of SSet.{u} Tᵒᵖ)
  have hTM : T_D.IsModelCompatible := isModelCompatible_local T τ M hMcof hMw
  have _ : IsCofibrant a := ha
  have _ : IsCofibrant b := hb
  -- Take M-fibrant replacements of `a` and `b`; both are M-bifibrant since `a, b` are cofibrant.
  let da := factorizationData
    (trivialCofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    (fibrations _) (terminal.from a)
  let db := factorizationData
    (trivialCofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    (fibrations _) (terminal.from b)
  have hRa_fib : IsFibrant da.Z := by
    rw [isFibrant_iff, fibration_iff, terminal.hom_ext (terminal.from da.Z) da.p]
    exact da.hp
  have hRb_fib : IsFibrant db.Z := by
    rw [isFibrant_iff, fibration_iff, terminal.hom_ext (terminal.from db.Z) db.p]
    exact db.hp
  have hja_cof : Cofibration da.i := (cofibration_iff _).2 da.hi.1
  have hjb_cof : Cofibration db.i := (cofibration_iff _).2 db.hi.1
  have hRa_cof : IsCofibrant da.Z := isCofibrant_of_cofibration da.i
  have hRb_cof : IsCofibrant db.Z := isCofibrant_of_cofibration db.i
  have hja_weq : WeakEquivalence da.i := (weakEquivalence_iff _).2 da.hi.2
  have hjb_weq : WeakEquivalence db.i := (weakEquivalence_iff _).2 db.hi.2
  -- Lift `f ≫ db.i` along the trivial cofibration `da.i` against `terminal.from db.Z`.
  have hlp : HasLiftingProperty da.i (terminal.from db.Z) :=
    hasLiftingProperty_of_wfs da.i (terminal.from db.Z) da.hi ((fibration_iff _).1 hRb_fib)
  have sq : CommSq (f ≫ db.i) da.i (terminal.from db.Z) (terminal.from da.Z) :=
    ⟨terminal.hom_ext _ _⟩
  let Rf : da.Z ⟶ db.Z := sq.lift
  have hRf_comm : da.i ≫ Rf = f ≫ db.i := sq.fac_left
  let Q := (weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ))).Q
  -- For every M-bifibrant `Z`, precomposition with `Q.map Rf` is a bijection on `Ho(M)`.
  have hpre_bij : ∀ Z : SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ),
      IsCofibrant Z → IsFibrant Z →
      Function.Bijective (fun g : Q.obj db.Z ⟶ Q.obj Z ↦ Q.map Rf ≫ g) := by
    intro Z hZc hZf
    have _ : IsIso (Q.map da.i) := Localization.inverts Q _ da.i da.hi.2
    have _ : IsIso (Q.map db.i) := Localization.inverts Q _ db.i db.hi.2
    have hja_w : simplicialGeometricWeakEquivalences (eHomWhiskerRight SSet.{u} da.i Z) :=
      (isIso_derivedMappingInto_map_iff T_D hTM Z da.i).1 inferInstance
    have hjb_w : simplicialGeometricWeakEquivalences (eHomWhiskerRight SSet.{u} db.i Z) :=
      (isIso_derivedMappingInto_map_iff T_D hTM Z db.i).1 inferInstance
    have hf_w : simplicialGeometricWeakEquivalences (eHomWhiskerRight SSet.{u} f Z) :=
      h Z hZc hZf
    have hcomp_eq : eHomWhiskerRight SSet.{u} Rf Z ≫ eHomWhiskerRight SSet.{u} da.i Z =
        eHomWhiskerRight SSet.{u} db.i Z ≫ eHomWhiskerRight SSet.{u} f Z := by
      rw [← eHomWhiskerRight_comp, ← eHomWhiskerRight_comp, hRf_comm]
    have hcomp_w : simplicialGeometricWeakEquivalences
        (eHomWhiskerRight SSet.{u} Rf Z ≫ eHomWhiskerRight SSet.{u} da.i Z) := by
      rw [hcomp_eq]
      exact simplicialGeometricWeakEquivalences.comp_mem _ _ hjb_w hf_w
    have _ : WeakEquivalence (eHomWhiskerRight SSet.{u} da.i Z) :=
      (weakEquivalence_iff _).2 hja_w
    have _ : WeakEquivalence (eHomWhiskerRight SSet.{u} Rf Z ≫ eHomWhiskerRight SSet.{u} da.i Z) :=
      (weakEquivalence_iff _).2 hcomp_w
    have hRf_w : simplicialGeometricWeakEquivalences (eHomWhiskerRight SSet.{u} Rf Z) :=
      (weakEquivalence_iff _).1
        (weakEquivalence_of_postcomp_of_fac
          (f := eHomWhiskerRight SSet.{u} Rf Z) (g := eHomWhiskerRight SSet.{u} da.i Z) rfl)
    have hpi0_bij : Function.Bijective (mapπ₀ (eHomWhiskerRight SSet.{u} Rf Z)) :=
      (isIso_iff_bijective (π₀Functor.map (eHomWhiskerRight SSet.{u} Rf Z))).1
        (simplicialGeometricWeakEquivalences_invertedBy_components _ hRf_w)
    let eA := T_D.mappingComponentsEquivHom hTM da.Z Z Q
    let eB := T_D.mappingComponentsEquivHom hTM db.Z Z Q
    have hcomm : (fun g : Q.obj db.Z ⟶ Q.obj Z ↦ Q.map Rf ≫ g) ∘ eB =
        eA ∘ mapπ₀ (eHomWhiskerRight SSet.{u} Rf Z) := by
      funext c
      obtain ⟨x, rfl⟩ := π₀.mk_surjective c
      change Q.map Rf ≫ Q.map (T_D.mappingVertexEquiv db.Z Z x) =
        Q.map (T_D.mappingVertexEquiv da.Z Z ((eHomWhiskerRight SSet.{u} Rf Z).app (op ⦋0⦌) x))
      rw [← Q.map_comp, mappingVertexEquiv_pre_comp]
    have hfun : (fun g : Q.obj db.Z ⟶ Q.obj Z ↦ Q.map Rf ≫ g) =
        (eA ∘ mapπ₀ (eHomWhiskerRight SSet.{u} Rf Z)) ∘ eB.symm := by
      funext g
      have := congrFun hcomm (eB.symm g)
      simpa using this
    rw [hfun]
    exact (eA.bijective.comp hpi0_bij).comp eB.symm.bijective
  -- Apply Yoneda in `Ho(M)` at `Z = da.Z` and `Z = db.Z` to invert `Q.map Rf`.
  obtain ⟨g, hRfg⟩ := (hpre_bij da.Z hRa_cof hRa_fib).2 (𝟙 (Q.obj da.Z))
  dsimp only at hRfg
  have hgRf : g ≫ Q.map Rf = 𝟙 (Q.obj db.Z) := by
    apply (hpre_bij db.Z hRb_cof hRb_fib).1
    dsimp only
    rw [← Category.assoc, hRfg, Category.id_comp, Category.comp_id]
  have hIsoRf : IsIso (Q.map Rf) := ⟨⟨g, hRfg, hgRf⟩⟩
  have hRf_weq : WeakEquivalence Rf := (weakEquivalence_iff_localization_isIso Rf).2 hIsoRf
  have hf_weq : WeakEquivalence f := by
    have h1 : WeakEquivalence (da.i ≫ Rf) := inferInstance
    rw [hRf_comm] at h1
    exact weakEquivalence_of_postcomp_of_fac (f := f) (g := db.i) rfl
  exact hMw ▸ (weakEquivalence_iff f).1 hf_weq

/-- **Saturation of `diagramLocalEquivalenceEdges T τ P`**: an edge of `diagramBifibrantNerve T P`
is a local weak equivalence if and only if every `W`-local vertex of `diagramBifibrantNerve T P`
is local for it. -/
theorem mem_diagramLocalEquivalenceEdges_iff_forall_isLocal
    (T : SmallSimplicialCategory.{u})
    (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (P : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    (hPfib : letI := P
      fibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.projectiveFibrations)
    (hPw : letI := P
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.diagramWeakEquivalences)
    (s : (Δ[1] : SSet.{u + 1}) ⟶ diagramBifibrantNerve T P) :
    let _ : (diagramBifibrantNerve T P).Quasicategory :=
      diagramBifibrantNerve_quasicategory_projective T P hPfib hPw
    s ∈ diagramLocalEquivalenceEdges T τ P ↔
      ∀ z : (diagramBifibrantNerve T P) _⦋0⦌,
        IsLocal (diagramLocalEquivalenceEdges T τ P) z →
          IsEquivalenceEdge (representedEdge z s) := by
  let _ : (diagramBifibrantNerve T P).Quasicategory :=
    diagramBifibrantNerve_quasicategory_projective T P hPfib hPw
  constructor
  · intro hs z hz
    exact (HypercompletePresentation.isLocal_iff _ _).1 hz s hs
  · intro hs
    obtain ⟨M, _, _, _, _, hMcof, hMw, _⟩ :=
      exists_simplicialDiagramLocalProjectiveSimplicialModel T τ
    have hPcof := cofibrations_eq_projectiveCofibrations (EnrichedCat.of SSet.{u} Tᵒᵖ) P hPfib hPw
    have hdomP : diagramBifibrantObjects T P
        (ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨0⟩⟩)).obj :=
      (ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨0⟩⟩)).property
    have hcodP : diagramBifibrantObjects T P
        (ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨1⟩⟩)).obj :=
      (ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨1⟩⟩)).property
    have hdomM : (letI := M; IsCofibrant
        (ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨0⟩⟩)).obj) :=
      (LocalModelStructure.isCofibrant_iff_of_cofibrations_eq M P
        (hMcof.trans hPcof.symm) _).2 hdomP.2.1
    have hcodM : (letI := M; IsCofibrant
        (ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨1⟩⟩)).obj) :=
      (LocalModelStructure.isCofibrant_iff_of_cofibrations_eq M P
        (hMcof.trans hPcof.symm) _).2 hcodP.2.1
    change diagramLocalWeakEquivalences T τ (diagramEdgeMap T P s)
    apply diagramLocalWeakEquivalence_of_forall_bifibrant_mapping T τ M hMcof hMw
      (diagramEdgeMap T P s) hdomM hcodM
    intro Z hZc hZf
    have hZP : diagramBifibrantObjects T P Z :=
      bifibrantDiagrams_local_le_projective T τ M P hMcof hMw hPcof hPw Z
        ⟨fun _ ↦ trivial, hZc, hZf⟩
    let z := diagramBifibrantNerveVertex T P hZP
    have hz_local : IsLocal (diagramLocalEquivalenceEdges T τ P) z :=
      (isFibrant_local_iff_isLocal T τ M P hMcof hMw hPfib hPw z).1
        (by rw [diagramVertex_diagramBifibrantNerveVertex]; exact hZf)
    have hrep := hs z hz_local
    have hmap := (diagramNerveMappingComparison T P hPfib hPw z s).1 hrep
    rwa [diagramVertex_diagramBifibrantNerveVertex] at hmap

/-- **Unconditional `h_inv` for `strictDiagramBifibrantNerve T P`**: discharges the saturation
hypothesis of `LocalClassIdentification.exists_categoricalEquivalence_hypercompletion_enriched_of_hinv`
and `LocalClassIdentification.mem_strictDiagramLocalEdges_iff_invertedBy_hypercompleteSheafification`. -/
theorem mem_strictDiagramLocalEdges_iff_forall_isLocal
    (T : SmallSimplicialCategory.{u})
    (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (P : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u})
    [(strictDiagramBifibrantNerve T P).Quasicategory]
    (s : (Δ[1] : SSet.{u + 1}) ⟶ strictDiagramBifibrantNerve T P) :
    s ∈ strictDiagramLocalEdges T τ P ↔
      ∀ z : (strictDiagramBifibrantNerve T P) _⦋0⦌,
        IsLocal (strictDiagramLocalEdges T τ P) z →
          IsEquivalenceEdge (representedEdge z s) :=
  mem_diagramLocalEquivalenceEdges_iff_forall_isLocal T τ P.model P.fibrations_eq P.weakEquivalences_eq s

/-- Canonical `ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u}` for any small simplicial
category `T`, assembled from `StrictSimplicialDiagrams.projectiveModel`. -/
def canonicalProjectiveModel (T : SmallSimplicialCategory.{u}) :
    ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u} :=
  letI : IsLocallyPresentable.{u} SSet.{u} := KanModelStructure.combinatorial.1
  letI : IsSmall.{u} SSet.modelCategoryQuillen.I.{u} := KanModelStructure.combinatorial.2.1
  letI : IsSmall.{u} SSet.modelCategoryQuillen.J.{u} := KanModelStructure.combinatorial.2.2.1
  StrictSimplicialDiagrams.projectiveModel (C := OpCat T)
    simplicialEnrichedTensors simplicialEnrichedCotensors
    simplicialEnrichedTensors_isModelCompatible
    SSet.modelCategoryQuillen.I SSet.modelCategoryQuillen.J
    (by rw [← SSet.rlp_monomorphisms, ← SSet.modelCategoryQuillen.cofibrations_eq, cofibrations_rlp])
    SSet.modelCategoryQuillen.fibrations_eq.symm

end Saturation

/-! ### Section 2: Unconditional locally Kan hypercompletion equivalence & `L a Θ` inversion -/

section LocallyKanHypercompletion

variable (T : SmallSimplicialCategory.{u})

/-- **Unconditional `L a Θ` inversion characterization** (for any locally Kan `T`, Grothendieck
topology `τ`, projective model `P`, sheafification reflector `a`, and hypercompletion reflector
`L`): an edge `s` of `strictDiagramBifibrantNerve T P` is a `τ`-local weak equivalence if and only
if `s` is inverted by `strictPrestackComparison T P ≫ a ≫ L`. -/
theorem mem_strictDiagramLocalEdges_iff_invertedBy_hypercompleteSheafification_unconditional
    [∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (P : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u})
    [(strictDiagramBifibrantNerve T P).Quasicategory]
    {a : presheaves (simplicialNerveFunctor.obj T) ⟶
      (sheavesOnSite (enrichedNerveTopology T τ) : SSet.{u + 1})}
    (ha : IsQuasicategoryLeftAdjoint a (sheavesOnSite (enrichedNerveTopology T τ)).ι)
    {L : (sheavesOnSite (enrichedNerveTopology T τ) : SSet.{u + 1}) ⟶
      (hypercompletion (sheavesOnSite (enrichedNerveTopology T τ) : SSet.{u + 1}) : SSet.{u + 1})}
    (hL : IsQuasicategoryLeftAdjoint L
      (hypercompletion (sheavesOnSite (enrichedNerveTopology T τ) : SSet.{u + 1})).ι)
    (s : (Δ[1] : SSet.{u + 1}) ⟶ strictDiagramBifibrantNerve T P) :
    s ∈ strictDiagramLocalEdges T τ P ↔
      s ∈ invertedArrows (strictPrestackComparison T P ≫ a ≫ L) :=
  mem_strictDiagramLocalEdges_iff_invertedBy_hypercompleteSheafification T τ P
    (mem_strictDiagramLocalEdges_iff_forall_isLocal T τ P) ha hL s

/-- **Unconditional locally Kan hypercompletion equivalence (compatible with `Θ`)**: for any
locally Kan small simplicial category `T`, Grothendieck topology `τ`, local projective model `M`,
and projective model `P`, there is a categorical equivalence
`F : diagramBifibrantNerve T M ⟶ hypercompletion (sheavesOnSite (enrichedNerveTopology T τ))`
compatible with `diagramBifibrantNerveInclusion ≫ strictPrestackComparison T P`. -/
theorem exists_categoricalEquivalence_hypercompletion_enrichedLocalModel_of_projective
    [∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (M : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    (P : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u})
    (hMcof : letI := M
      cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.projectiveCofibrations)
    (hMw : letI := M
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        diagramLocalWeakEquivalences T τ) :
    ∃ F : diagramBifibrantNerve T M ⟶
        (hypercompletion (sheavesOnSite (enrichedNerveTopology T τ) : SSet.{u + 1}) : SSet.{u + 1}),
      F ≫ (hypercompletion _).ι ≫ (sheavesOnSite (enrichedNerveTopology T τ)).ι =
          diagramBifibrantNerveInclusion T τ M P.model hMcof hMw
            (cofibrations_eq_projectiveCofibrations (EnrichedCat.of SSet.{u} Tᵒᵖ) P.model
              P.fibrations_eq P.weakEquivalences_eq)
            P.weakEquivalences_eq ≫
            strictPrestackComparison T P ∧
        SSet.categoricalEquivalences F := by
  let _ : (strictDiagramBifibrantNerve T P).Quasicategory :=
    diagramBifibrantNerve_quasicategory_projective T P.model P.fibrations_eq P.weakEquivalences_eq
  obtain ⟨F₀, hF₀, hF₀e⟩ := exists_categoricalEquivalence_hypercompletion_enriched_of_hinv T τ P
    (mem_strictDiagramLocalEdges_iff_forall_isLocal T τ P)
  let eIso := diagramBifibrantNerveLocalIso T τ M P.model hMcof hMw
    P.fibrations_eq P.weakEquivalences_eq
  refine ⟨eIso.hom ≫ F₀, ?_, ?_⟩
  · rw [Category.assoc, hF₀, ← Category.assoc]
    exact congrArg (· ≫ strictPrestackComparison T P)
      (diagramBifibrantNerveLocalIso_hom_ι T τ M P.model hMcof hMw
        P.fibrations_eq P.weakEquivalences_eq)
  · exact SSet.categoricalEquivalences.comp_mem _ _
      (SSet.categoricalEquivalences.of_isIso _) hF₀e

/-- **Unconditional locally Kan hypercompletion equivalence**: for any locally Kan small simplicial
category `T`, Grothendieck topology `τ` on `ComponentCategory.{u} T`, and enriched local projective
model structure `M`, the coherent nerve `diagramBifibrantNerve T M` is categorically equivalent to
`Shv(N(T))^∧`. -/
theorem exists_categoricalEquivalence_hypercompletion_enrichedLocalModel
    [∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (M : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    (hMcof : letI := M
      cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.projectiveCofibrations)
    (hMw : letI := M
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        diagramLocalWeakEquivalences T τ) :
    ∃ F : diagramBifibrantNerve T M ⟶
        (hypercompletion (sheavesOnSite (enrichedNerveTopology T τ) : SSet.{u + 1}) : SSet.{u + 1}),
      SSet.categoricalEquivalences F := by
  obtain ⟨F, -, hF⟩ :=
    exists_categoricalEquivalence_hypercompletion_enrichedLocalModel_of_projective T τ M
      (canonicalProjectiveModel T) hMcof hMw
  exact ⟨F, hF⟩

end LocallyKanHypercompletion

/-! ### Section 3: Unconditional arbitrary-base HTT Remark 6.5.2.15 -/

section ArbitraryBaseRemark65215

variable (T : SmallSimplicialCategory.{u})

/-- **HTT Remark 6.5.2.15 (arbitrary-base hypercompletion equivalence).** For ANY small simplicial
category `T` (not assumed locally Kan), ANY Grothendieck topology `τ` on `ComponentCategory.{u} T`,
and ANY enriched local projective model structure `M` on `SimplicialDiagramCategory (O T)`, there
exists a locally Kan Bergner fibrant replacement `r : T ⟶ T_fib` and a categorical equivalence
`F : diagramBifibrantNerve T M ⟶ hypercompletion (sheavesOnSite (enrichedNerveTopology T_fib τ_fib))`
into the hypercompletion of sheaves on the coherent nerve of `T_fib`. -/
theorem exists_categoricalEquivalence_hypercompletion_arbitraryEnrichedSite
    (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (M : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    (hMcof : letI := M
      cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.projectiveCofibrations)
    (hMw : letI := M
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        diagramLocalWeakEquivalences T τ) :
    ∃ (T_fib : SmallSimplicialCategory.{u}) (r : T ⟶ T_fib) (hr : bergnerWeakEquivalences r)
      (hKan : ∀ x y : T_fib, (x ⟶[SSet.{u}] y).KanComplex),
      letI : ∀ x y : T_fib, (x ⟶[SSet.{u}] y).KanComplex := hKan
      let τ_fib := transportTopology (componentCategoryEquivOfBergner r hr) τ
      ∃ F : diagramBifibrantNerve T M ⟶
          (hypercompletion (sheavesOnSite (enrichedNerveTopology T_fib τ_fib) : SSet.{u + 1}) :
            SSet.{u + 1}),
        SSet.categoricalEquivalences F := by
  obtain ⟨T_fib, r, hr, M_fib, hKan, ⟨_, _, _, hM_fib_cof, hM_fib_w⟩, f, _, hf, _⟩ :=
    exists_bergnerFibrantReplacement_localDiagramBifibrantNerve_equivalence T τ M hMcof hMw
  let _ : ∀ x y : T_fib, (x ⟶[SSet.{u}] y).KanComplex := hKan
  let τ_fib := transportTopology (componentCategoryEquivOfBergner r hr) τ
  obtain ⟨F_fib, hF_fib⟩ :=
    exists_categoricalEquivalence_hypercompletion_enrichedLocalModel T_fib τ_fib M_fib
      hM_fib_cof hM_fib_w
  exact ⟨T_fib, r, hr, hKan, f ≫ F_fib,
    SSet.categoricalEquivalences.comp_mem _ _ hf hF_fib⟩

/-- **HTT Remark 6.5.2.15 (hypercomplete ∞-topos corollary, part 1).** For any small simplicial
category `T`, Grothendieck topology `τ` on `ComponentCategory.{u} T`, and enriched local projective
model structure `M`, the coherent nerve `diagramBifibrantNerve T M` is an `∞`-topos. -/
theorem isInfinityTopos_diagramBifibrantNerve_localModel
    (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (M : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    (hMcof : letI := M
      cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.projectiveCofibrations)
    (hMw : letI := M
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        diagramLocalWeakEquivalences T τ) :
    IsInfinityTopos.{u, u + 1} (diagramBifibrantNerve T M) := by
  have _ : (diagramBifibrantNerve T M).Quasicategory :=
    diagramBifibrantNerve_quasicategory_local T τ M hMcof hMw
  obtain ⟨T_fib, r, hr, hKan, F, hF⟩ :=
    exists_categoricalEquivalence_hypercompletion_arbitraryEnrichedSite T τ M hMcof hMw
  let _ : ∀ x y : T_fib, (x ⟶[SSet.{u}] y).KanComplex := hKan
  exact (isInfinityTopos_hypercompletion_sheavesOnSite_enrichedNerveTopology T_fib
    (transportTopology (componentCategoryEquivOfBergner r hr) τ)).of_categoricalEquivalences_target hF

/-- **HTT Remark 6.5.2.15 (hypercomplete ∞-topos corollary, part 2).** For any small simplicial
category `T`, Grothendieck topology `τ` on `ComponentCategory.{u} T`, and enriched local projective
model structure `M`, the coherent nerve `diagramBifibrantNerve T M` is hypercomplete. -/
theorem hypercompletion_diagramBifibrantNerve_localModel_eq_top
    (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (M : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    (hMcof : letI := M
      cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.projectiveCofibrations)
    (hMw : letI := M
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        diagramLocalWeakEquivalences T τ) :
    hypercompletion (diagramBifibrantNerve T M) = ⊤ := by
  have _ : (diagramBifibrantNerve T M).Quasicategory :=
    diagramBifibrantNerve_quasicategory_local T τ M hMcof hMw
  obtain ⟨T_fib, r, hr, hKan, F, hF⟩ :=
    exists_categoricalEquivalence_hypercompletion_arbitraryEnrichedSite T τ M hMcof hMw
  let _ : ∀ x y : T_fib, (x ⟶[SSet.{u}] y).KanComplex := hKan
  exact LocalModelStructure.hypercompletion_eq_top_of_categoricalEquivalences hF
    (isInfinityTopos_hypercompletion_sheavesOnSite_enrichedNerveTopology T_fib
      (transportTopology (componentCategoryEquivOfBergner r hr) τ))
    (hypercompletion_sheavesOnSite_enrichedNerveTopology_eq_top T_fib
      (transportTopology (componentCategoryEquivOfBergner r hr) τ))

/-- **HTT Remark 6.5.2.15 (complete printed statement).** For every small simplicial category `T`
and Grothendieck topology `τ` on `ComponentCategory.{u} T`, the category of enriched simplicial
presheaves `SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)` carries a left-proper,
combinatorial, simplicial local projective model structure `M` whose cofibrations are the
projective cofibrations and whose weak equivalences are `diagramLocalWeakEquivalences T τ`; its
coherent nerve `diagramBifibrantNerve T M` of fibrant-cofibrant objects is categorically equivalent
to the hypercompletion `Shv(N(T_fib))^∧` for a locally Kan Bergner fibrant replacement
`r : T ⟶ T_fib`, and in particular `diagramBifibrantNerve T M` is a hypercomplete `∞`-topos. -/
theorem exists_enrichedLocalProjectiveModel_hypercompletion
    (τ : GrothendieckTopology (ComponentCategory.{u} T)) :
    ∃ M : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)),
      (letI := M; IsLeftProper (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ))) ∧
      (letI := M; IsCombinatorialModelCategory.{u}
        (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ))) ∧
      (letI := M; IsSimplicialModelCategory.{u}
        (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ))) ∧
      (letI := M; cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.projectiveCofibrations) ∧
      (letI := M; weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        diagramLocalWeakEquivalences T τ) ∧
      (∃ (T_fib : SmallSimplicialCategory.{u}) (r : T ⟶ T_fib) (hr : bergnerWeakEquivalences r)
          (hKan : ∀ x y : T_fib, (x ⟶[SSet.{u}] y).KanComplex),
        letI : ∀ x y : T_fib, (x ⟶[SSet.{u}] y).KanComplex := hKan
        let τ_fib := transportTopology (componentCategoryEquivOfBergner r hr) τ
        ∃ F : diagramBifibrantNerve T M ⟶
            (hypercompletion (sheavesOnSite (enrichedNerveTopology T_fib τ_fib) : SSet.{u + 1}) :
              SSet.{u + 1}),
          SSet.categoricalEquivalences F) ∧
      IsInfinityTopos.{u, u + 1} (diagramBifibrantNerve T M) ∧
      hypercompletion (diagramBifibrantNerve T M) = ⊤ := by
  obtain ⟨M, hLP, hComb, hSM, _, hMcof, hMw, _⟩ :=
    exists_simplicialDiagramLocalProjectiveSimplicialModel T τ
  exact ⟨M, hLP, hComb, hSM, hMcof, hMw,
    exists_categoricalEquivalence_hypercompletion_arbitraryEnrichedSite T τ M hMcof hMw,
    isInfinityTopos_diagramBifibrantNerve_localModel T τ M hMcof hMw,
    hypercompletion_diagramBifibrantNerve_localModel_eq_top T τ M hMcof hMw⟩

end ArbitraryBaseRemark65215

end

end HigherToposTheory.EnrichedSiteLocalModel
