module

import HigherToposTheory.Chapter5.OrdinarySiftedCategories
import HigherToposTheory.Chapter6.EnrichedSiteLocalModel.PrestackComparison
import HigherToposTheory.Chapter6.EnrichedSiteLocalModel.LocalClassIdentification
import HigherToposTheory.Chapter6.HypercompleteModelPresentation
import HigherToposTheory.Chapter6.LocalModelStructure.LocalEquivalences
import HigherToposTheory.Chapter6.LocalModelStructure.LocallySurjectiveConverse
import HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheavesComparison
import HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheavesTopologicalLocalization
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.SingleObj

/-!
# Examples and discriminating controls for `EnrichedSiteLocalModel.LocalClassIdentification` (Toward HTT 6.5.2.15)

Exercises the enriched local-class identification machinery of
`HigherToposTheory.Chapter6.EnrichedSiteLocalModel.LocalClassIdentification` on a concrete
non-discrete locally Kan simplicial category `enrichedOneCat` (hom space
`G = nerve (SingleObj Bit)`, a non-contractible Kan complex):

## Attribution

- `@Yonoha`, [Hub `#4085#issuecomment-8164007239`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4085#issuecomment-8164007239)
  (Steps 2–3 enriched local-class identification route toward HTT Remark 6.5.2.15),
- `@Yonoha`, [Hub `#4085#issuecomment-8026443555`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4085#issuecomment-8026443555)
  (one-object `C₂`-enriched locally Kan category `enrichedOneCat` with `G = nerve (SingleObj Bit)`).

## Controls proved here

1. **Positive witnesses on `(enrichedOneCat, ⊥, M)`**:
   - `componentSieveOfNerveSieve_mem_iff_enrichedOneCat`: sieve-membership bridge between
     `τ = ⊥` on `ComponentCategory enrichedOneCat` and `enrichedNerveTopology enrichedOneCat ⊥`.
   - `isInfinityTopos_sheavesOnSite_enrichedOneCat` and
     `isInfinityTopos_hypercompletion_enrichedOneCat`: both `Shv(N(enrichedOneCat), J)` and
     its hypercompletion are `∞`-topoi.
   - `projectiveFibrations_sieveSubfunctorInclusion_top` and
     `diagramLocalWeakEquivalences_sieveSubfunctorInclusion_top`: for the maximal covering sieve
     `⊤`, `sieveSubfunctorInclusion enrichedOneCat ⊤` is both a projective fibration and a
     diagram local weak equivalence.
   - `coveringSubobjectMaps_strictRepresentative_enrichedOneCat`: discharges `hT`
     (`exists_arrowIso_sieveStrictEdge_strictPrestackComparison`) on `(enrichedOneCat, ⊥, M)`.
   - `strictDiagramLocalEdges_iff_infinityConnective_enrichedOneCat`: exercises `hconn`
     (`mem_strictDiagramLocalEdges_iff_mem_infinityConnectiveEdges`) on `(enrichedOneCat, ⊥, M)`.
2. **Sharp negative and moving controls (varying the sieve `⊤` vs `⊥`, and varying the topology
   `⊥` vs `⊤`)**:
   - For the empty sieve `⊥ : Sieve (of (C := enrichedOneCat) ())`,
     `sieveSubfunctorInclusion enrichedOneCat ⊥` is still a projective fibration, yet under the
     trivial topology `τ = ⊥`:
     * `not_hasLocalZeroLifts_sieveSubfunctorInclusion_bot`: fails `HasLocalZeroLifts`,
     * `not_diagramLocalWeakEquivalences_sieveSubfunctorInclusion_bot`: fails
       `diagramLocalWeakEquivalences`,
     * `not_mem_strictDiagramLocalEdges_sBot` and `not_isLocallySurjective_sBot`: after
       projective cofibrant replacement, its bifibrant nerve edge `sBot` fails BOTH
       `strictDiagramLocalEdges enrichedOneCat ⊥ M` and `IsLocallySurjective` in `P(N(T))`.
   - Moving the topology on the SAME category `enrichedOneCat` and the SAME strict edge `sBot`
     from `τ = ⊥` to the indiscrete topology `τ = ⊤` flips membership:
     * `diagramLocalWeakEquivalences_sieveSubfunctorInclusion_bot_top` and
       `mem_strictDiagramLocalEdges_sBot_top`: `sBot ∈ strictDiagramLocalEdges enrichedOneCat ⊤ M`.
-/

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory
  CartesianMonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.StrictSimplicialDiagrams
  HigherToposTheory.EnrichedSiteLocalModel
  HigherToposTheory.EnrichedPresheafEmbedding
  HigherToposTheory.EnrichedFunctorCategory
  HigherToposTheory.SiteSheaves HigherToposTheory.LocalEquivalences
  HigherToposTheory.HypercompletePresentation
  HigherToposTheory.LocalModelStructure
  HigherToposTheory.PresheafModels
open LeanFormalizations.Quasicategories
open SimplicialComponents (of)

namespace HigherToposTheory.Examples.EnrichedSiteLocalClassIdentification

/-! ### Auxiliary inductive type (declared before opening `Simplicial` notation) -/

inductive Bit
  | e
  | s
  deriving DecidableEq

def plus : Bit → Bit → Bit
  | .e, b => b
  | .s, .e => .s
  | .s, .s => .e

instance : Group Bit where
  mul := plus
  one := .e
  inv := id
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; rfl
  mul_one := by intro a; cases a <;> rfl
  inv_mul_cancel := by intro a; cases a <;> rfl

open scoped Simplicial SimplicialSelfEnrichment MonoidalCategory SSet.modelCategoryQuillen

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] kanQuillenModelCategory

local notation "OpCat" => NativeCoherentOpposite.O

/-! ### 1. One-object locally Kan `C₂`-enriched category `enrichedOneCat` -/

abbrev C₂Cat := SingleObj Bit
abbrev G : SSet.{0} := nerve C₂Cat
abbrev Sq (n : ℕ) := ComposableArrows C₂Cat n
abbrev v : C₂Cat := SingleObj.star Bit

theorem eqToHom_one {x y : C₂Cat} (h : x = y) : eqToHom h = (1 : Bit) := by
  subst y
  rfl

theorem chain_ext {n : ℕ} {a b : Sq n}
    (h : ∀ (i : ℕ) (hi : i < n), a.map' i (i + 1) = b.map' i (i + 1)) : a = b := by
  apply ComposableArrows.ext (fun _ ↦ Subsingleton.elim _ _)
  intro i hi
  rw [h i hi, eqToHom_one, SingleObj.comp_as_mul, SingleObj.comp_as_mul]
  change (b.map' i (i + 1) : Bit) = (1 : Bit) * (b.map' i (i + 1) : Bit) * (1 : Bit)
  simp

def zeroChain (n : ℕ) : Sq n := (Functor.const _).obj v

def addChain {n : ℕ} (a b : Sq n) : Sq n where
  obj _ := v
  map f := plus (a.map f) (b.map f)
  map_id i := by
    rw [a.map_id, b.map_id]
    rfl
  map_comp f g := by
    rw [a.map_comp, b.map_comp]
    change plus (plus (a.map g) (a.map f)) (plus (b.map g) (b.map f)) =
      plus (plus (a.map g) (b.map g)) (plus (a.map f) (b.map f))
    exact (show ∀ x y z w : Bit, plus (plus x y) (plus z w) = plus (plus x z) (plus y w) from by
      intro x y z w; cases x <;> cases y <;> cases z <;> cases w <;> rfl) _ _ _ _

def unitMap : 𝟙_ SSet.{0} ⟶ G where
  app n := ↾fun _ ↦ zeroChain n.unop.len
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    apply chain_ext
    intro i hi
    rfl

def addMap : G ⊗ G ⟶ G where
  app _ := ↾fun z ↦ addChain z.1 z.2
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro z
    apply chain_ext
    intro i hi
    rfl

theorem add_zero_left (n : ℕ) (a : Sq n) : addChain (zeroChain n) a = a := by
  apply chain_ext
  intro i hi
  rfl

theorem add_zero_right (n : ℕ) (a : Sq n) : addChain a (zeroChain n) = a := by
  apply chain_ext
  intro i hi
  change plus (a.map' i (i + 1)) .e = a.map' i (i + 1)
  exact (show ∀ x : Bit, plus x .e = x from by intro x; cases x <;> rfl) _

theorem add_assoc {n : ℕ} (a b c : Sq n) :
    addChain (addChain a b) c = addChain a (addChain b c) := by
  apply chain_ext
  intro i hi
  change plus (plus (a.map' i (i + 1)) (b.map' i (i + 1))) (c.map' i (i + 1)) =
    plus (a.map' i (i + 1)) (plus (b.map' i (i + 1)) (c.map' i (i + 1)))
  exact (show ∀ x y z : Bit, plus (plus x y) z = plus x (plus y z) from by
    intro x y z; cases x <;> cases y <;> cases z <;> rfl) _ _ _

instance enrichedOne : EnrichedCategory SSet.{0} Unit where
  Hom _ _ := G
  id _ := unitMap
  comp _ _ _ := addMap
  id_comp _ _ := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    exact add_zero_left _ x
  comp_id _ _ := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    exact add_zero_right _ x
  assoc _ _ _ _ := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    exact add_assoc x.1 x.2.1 x.2.2

/-- Bundled `SmallSimplicialCategory.{0}` for the one-object `C₂`-enriched category. -/
def enrichedOneCat : SmallSimplicialCategory.{0} :=
  EnrichedCat.of SSet.{0} Unit

/-- `G = nerve (SingleObj Bit)` is a Kan complex because `SingleObj Bit` is a groupoid. -/
instance kanComplex_G : G.KanComplex := by
  let : Groupoid C₂Cat := SingleObj.groupoid Bit
  exact kanComplex_nerve_of_isGroupoid C₂Cat

/-- `enrichedOneCat` is locally Kan. -/
instance locallyKan_enrichedOneCat (x y : enrichedOneCat) : (x ⟶[SSet.{0}] y).KanComplex :=
  kanComplex_G

/-- Trivial Grothendieck topology on `ComponentCategory enrichedOneCat` (only `⊤` covers). -/
abbrev trivialCompTop : GrothendieckTopology (SimplicialComponents.ComponentCategory.{0} enrichedOneCat) := ⊥

/-- Indiscrete Grothendieck topology on `ComponentCategory enrichedOneCat` (every sieve covers). -/
abbrev indiscreteCompTop : GrothendieckTopology (SimplicialComponents.ComponentCategory.{0} enrichedOneCat) := ⊤

/-! ### 2. Positive witnesses on `(enrichedOneCat, trivialCompTop, M)` -/

theorem componentSieveOfNerveSieve_mem_iff_enrichedOneCat
    (R : Sieve (SSet.HomotopyCategory.mk
      (X := simplicialNerveFunctor.obj enrichedOneCat)
      (EnrichedSiteLocalModel.nerveVertex enrichedOneCat ()))) :
    componentSieveOfNerveSieve enrichedOneCat R ∈ trivialCompTop (of ()) ↔
      (sieveEquivObjectSieve (EnrichedSiteLocalModel.nerveVertex enrichedOneCat ())) R ∈
        (enrichedNerveTopology enrichedOneCat trivialCompTop).sieves
          (EnrichedSiteLocalModel.nerveVertex enrichedOneCat ()) :=
  componentSieveOfNerveSieve_mem_iff enrichedOneCat trivialCompTop R

theorem isInfinityTopos_sheavesOnSite_enrichedOneCat :
    IsInfinityTopos.{0, 1}
      (sheavesOnSite (enrichedNerveTopology enrichedOneCat trivialCompTop) : SSet.{1}) :=
  isInfinityTopos_sheavesOnSite_enrichedNerveTopology enrichedOneCat trivialCompTop

theorem isInfinityTopos_hypercompletion_enrichedOneCat :
    IsInfinityTopos.{0, 1}
      (hypercompletion
        (sheavesOnSite (enrichedNerveTopology enrichedOneCat trivialCompTop) : SSet.{1}) :
        SSet.{1}) :=
  isInfinityTopos_hypercompletion_sheavesOnSite_enrichedNerveTopology enrichedOneCat trivialCompTop

theorem projectiveFibrations_sieveSubfunctorInclusion_top :
    EnrichedFunctorCategory.projectiveFibrations
      (sieveSubfunctorInclusion enrichedOneCat (⊤ : Sieve (of (C := enrichedOneCat) ()))) :=
  projectiveFibrations_sieveSubfunctorInclusion enrichedOneCat ⊤

theorem diagramLocalWeakEquivalences_sieveSubfunctorInclusion_top :
    diagramLocalWeakEquivalences enrichedOneCat trivialCompTop
      (sieveSubfunctorInclusion enrichedOneCat (⊤ : Sieve (of (C := enrichedOneCat) ()))) :=
  diagramLocalWeakEquivalences_sieveSubfunctorInclusion enrichedOneCat trivialCompTop
    (trivialCompTop.top_mem _)

theorem coveringSubobjectMaps_strictRepresentative_enrichedOneCat
    (M : ProjectiveModel (OpCat enrichedOneCat) simplicialEnrichedTensors.{0})
    {t : (Δ[1] : SSet.{1}) ⟶ presheaves (simplicialNerveFunctor.obj enrichedOneCat)}
    (ht : t ∈ SiteSheaves.coveringSubobjectMaps
      (enrichedNerveTopology enrichedOneCat trivialCompTop)) :
    ∃ s ∈ strictDiagramLocalEdges enrichedOneCat trivialCompTop M,
      Nonempty (arrowOf (s ≫ strictPrestackComparison enrichedOneCat M) ≅ arrowOf t) :=
  exists_arrowIso_sieveStrictEdge_strictPrestackComparison enrichedOneCat trivialCompTop M ht

theorem strictDiagramLocalEdges_iff_infinityConnective_enrichedOneCat
    (M : ProjectiveModel (OpCat enrichedOneCat) simplicialEnrichedTensors.{0})
    (s : (Δ[1] : SSet.{1}) ⟶ strictDiagramBifibrantNerve enrichedOneCat M)
    (g : (Δ[1] : SSet.{1}) ⟶
      (sheavesOnSite (enrichedNerveTopology enrichedOneCat trivialCompTop) : SSet.{1}))
    (hg : g ≫ (sheavesOnSite (enrichedNerveTopology enrichedOneCat trivialCompTop)).ι =
      s ≫ strictPrestackComparison enrichedOneCat M) :
    s ∈ strictDiagramLocalEdges enrichedOneCat trivialCompTop M ↔
      g ∈ infinityConnectiveEdges
        (sheavesOnSite (enrichedNerveTopology enrichedOneCat trivialCompTop) : SSet.{1}) :=
  mem_strictDiagramLocalEdges_iff_mem_infinityConnectiveEdges
    enrichedOneCat trivialCompTop M s g hg

/-! ### 3. Sharp negative & moving controls: empty sieve `⊥` under `trivialCompTop` vs `indiscreteCompTop` -/

abbrev botSieve : Sieve (of (C := enrichedOneCat) ()) := ⊥

theorem projectiveFibrations_sieveSubfunctorInclusion_bot :
    EnrichedFunctorCategory.projectiveFibrations
      (sieveSubfunctorInclusion enrichedOneCat botSieve) :=
  projectiveFibrations_sieveSubfunctorInclusion enrichedOneCat botSieve

theorem not_hasLocalZeroLifts_sieveSubfunctorInclusion_bot :
    ¬ HasLocalZeroLifts (robustVertexTopology enrichedOneCat trivialCompTop)
      ((diagramDegreeZeroRestriction enrichedOneCat).map
        (sieveSubfunctorInclusion enrichedOneCat botSieve)) := by
  intro h
  have hmem := h (toVertex (T := enrichedOneCat) ()) (zeroChain 0)
  have hbot : (⊥ : Sieve (toVertex (T := enrichedOneCat) ())) ∈
      robustVertexTopology enrichedOneCat trivialCompTop (toVertex (T := enrichedOneCat) ()) := by
    refine GrothendieckTopology.superset_covering _ (fun {y} f hf ↦ ?_) hmem
    rcases hf with ⟨x, -⟩
    exact False.elim ((mem_componentUnion_vertex _ x.1).1 x.2)
  have hcov : (⊥ : Sieve (of (C := enrichedOneCat) ())) ∈ trivialCompTop (of ()) := by
    refine (sievePreimage_mem_robustVertexTopology_iff
      enrichedOneCat trivialCompTop (⊥ : Sieve (of (C := enrichedOneCat) ()))).1 ?_
    exact GrothendieckTopology.superset_covering _ (fun {y} f hf ↦ False.elim hf) hbot
  change (⊥ : Sieve (of (C := enrichedOneCat) ())) = ⊤ at hcov
  have hid : (⊥ : Sieve (of (C := enrichedOneCat) ())).arrows (𝟙 (of (C := enrichedOneCat) ())) := by
    rw [hcov]; trivial
  exact hid

private theorem diagramDegreeZeroRestriction_map_app_enrichedOneCat
    {E B : EnrichedFunctorCategory SSet.{0} (OpCat enrichedOneCat) SSet.{0}} (f : E ⟶ B)
    (c : (vertexCategory enrichedOneCat)ᵒᵖ) :
    ((diagramDegreeZeroRestriction enrichedOneCat).map f).app c =
      EnrichedFunctorCategory.component f (op (ofVertex c.unop)) :=
  (degreeZeroRestriction_map_app enrichedOneCat _ c).trans
    (simplicialPresheafDiagramEquiv_inverse_map_component enrichedOneCat f (ofVertex c.unop))

theorem not_diagramLocalWeakEquivalences_sieveSubfunctorInclusion_bot :
    ¬ diagramLocalWeakEquivalences enrichedOneCat trivialCompTop
      (sieveSubfunctorInclusion enrichedOneCat botSieve) := by
  intro hloc
  have hlifts : HasLocalSimplicialLifts (robustVertexTopology enrichedOneCat trivialCompTop)
      ((diagramDegreeZeroRestriction enrichedOneCat).map
        (sieveSubfunctorInclusion enrichedOneCat botSieve)) :=
    (isLocalEquivalence_iff_hasLocalSimplicialLifts
      (robustVertexTopology enrichedOneCat trivialCompTop) _
      (fun c ↦ sieveSubfunctor_objectwiseKan enrichedOneCat botSieve (op (ofVertex c.unop)))
      (fun c ↦ locallyKan_enrichedOneCat (ofVertex c.unop) ())
      (fun c ↦ (fibration_iff _).2 <| by
        rw [diagramDegreeZeroRestriction_map_app_enrichedOneCat]
        exact projectiveFibrations_sieveSubfunctorInclusion_bot (op (ofVertex c.unop)))).1 hloc
  have hzero : HasLocalZeroLifts (robustVertexTopology enrichedOneCat trivialCompTop)
      ((diagramDegreeZeroRestriction enrichedOneCat).map
        (sieveSubfunctorInclusion enrichedOneCat botSieve)) :=
    (hasLocalZeroLifts_iff_strictLiftSieve_zero _ _).2 fun c u v hsq ↦ hlifts c 0 u v hsq
  exact not_hasLocalZeroLifts_sieveSubfunctorInclusion_bot hzero

/-- Projective cofibrant replacement of `sieveSubfunctor enrichedOneCat botSieve`, producing a
concrete projectively bifibrant edge `sBot` whose local-equivalence status flips when the topology
moves from `trivialCompTop` (`⊥`) to `indiscreteCompTop` (`⊤`). -/
def botReplacementData
    (M : ProjectiveModel (OpCat enrichedOneCat) simplicialEnrichedTensors.{0}) :=
  letI := M.model
  MorphismProperty.factorizationData (cofibrations _) (trivialFibrations _)
    (initial.to (sieveSubfunctor enrichedOneCat botSieve))

def botReplacementArrow
    (M : ProjectiveModel (OpCat enrichedOneCat) simplicialEnrichedTensors.{0}) :
    (Δ[1] : SSet.{1}) ⟶ strictDiagramBifibrantNerve enrichedOneCat M :=
  letI := M.model
  let d := botReplacementData M
  have hcQ : IsCofibrant d.Z := by
    rw [isCofibrant_iff, cofibration_iff]
    have : initial.to d.Z = d.i := initialIsInitial.hom_ext _ _
    rw [this]; exact d.hi
  have hfS : IsFibrant (sieveSubfunctor enrichedOneCat botSieve) := by
    rw [isFibrant_iff, fibration_iff]
    rw [terminalIsTerminal.hom_ext (terminal.from (sieveSubfunctor enrichedOneCat botSieve))
      (sieveSubfunctorInclusion enrichedOneCat botSieve ≫
        terminal.from (strictRepresentable enrichedOneCat ()))]
    exact (fibrations _).comp_mem _ _
      (M.fibrations_eq ▸ projectiveFibrations_sieveSubfunctorInclusion_bot)
      ((fibration_iff _).1 ((isFibrant_iff _).1
        (strictRepresentable_isFibrant enrichedOneCat M ())))
  have hfQ : IsFibrant d.Z := by
    rw [isFibrant_iff, fibration_iff]
    rw [terminalIsTerminal.hom_ext (terminal.from d.Z)
      (d.p ≫ terminal.from (sieveSubfunctor enrichedOneCat botSieve))]
    exact (fibrations _).comp_mem _ _ d.hp.1 ((fibration_iff _).1 ((isFibrant_iff _).1 hfS))
  strictBifibrantArrow enrichedOneCat M hcQ hfQ
    (strictRepresentable_isCofibrant enrichedOneCat M ())
    (strictRepresentable_isFibrant enrichedOneCat M ())
    (d.p ≫ sieveSubfunctorInclusion enrichedOneCat botSieve)

/-- Negative control: under `trivialCompTop` (`⊥`), `botReplacementArrow M` is NOT a local edge. -/
theorem not_mem_strictDiagramLocalEdges_botReplacement
    (M : ProjectiveModel (OpCat enrichedOneCat) simplicialEnrichedTensors.{0}) :
    botReplacementArrow M ∉ strictDiagramLocalEdges enrichedOneCat trivialCompTop M := by
  let := M.model
  let d := botReplacementData M
  intro hmem
  have hloc : diagramLocalWeakEquivalences enrichedOneCat trivialCompTop
      (d.p ≫ sieveSubfunctorInclusion enrichedOneCat botSieve) :=
    (strictDiagramLocalEdges_strictBifibrantArrow_iff enrichedOneCat trivialCompTop M _ _ _ _ _).1
      hmem
  have hp_weq : EnrichedFunctorCategory.diagramWeakEquivalences d.p :=
    M.weakEquivalences_eq ▸ d.hp.2
  have hp_loc : localEquivalences (robustVertexTopology enrichedOneCat trivialCompTop)
      ((diagramDegreeZeroRestriction enrichedOneCat).map d.p) :=
    diagramWeakEquivalences_le_localEquivalences (robustVertexTopology enrichedOneCat trivialCompTop)
      _ (fun x ↦ by
        rw [diagramDegreeZeroRestriction_map_app_enrichedOneCat]
        exact hp_weq (op (ofVertex x.unop)))
  have hbot_loc : diagramLocalWeakEquivalences enrichedOneCat trivialCompTop
      (sieveSubfunctorInclusion enrichedOneCat botSieve) := by
    change localEquivalences (robustVertexTopology enrichedOneCat trivialCompTop)
      ((diagramDegreeZeroRestriction enrichedOneCat).map
        (sieveSubfunctorInclusion enrichedOneCat botSieve))
    have hcomp : localEquivalences (robustVertexTopology enrichedOneCat trivialCompTop)
        ((diagramDegreeZeroRestriction enrichedOneCat).map d.p ≫
          (diagramDegreeZeroRestriction enrichedOneCat).map
            (sieveSubfunctorInclusion enrichedOneCat botSieve)) := by
      rw [← Functor.map_comp]
      exact hloc
    exact (localEquivalences_hasTwoOutOfThreeProperty
      (robustVertexTopology enrichedOneCat trivialCompTop)).of_precomp _ _ hp_loc hcomp
  exact not_diagramLocalWeakEquivalences_sieveSubfunctorInclusion_bot hbot_loc

/-- Negative control in `P(N(T))`: under `trivialCompTop`, the image of `botReplacementArrow M`
under `strictPrestackComparison` is NOT locally surjective (discriminating `HasLocalZeroLifts ↔
IsLocallySurjective`). -/
theorem not_isLocallySurjective_botReplacement
    (M : ProjectiveModel (OpCat enrichedOneCat) simplicialEnrichedTensors.{0}) :
    ¬ IsLocallySurjective (enrichedNerveTopology enrichedOneCat trivialCompTop)
      (edgeOfMap (botReplacementArrow M ≫ strictPrestackComparison enrichedOneCat M)) := by
  let := M.model
  let d := botReplacementData M
  intro hls
  have hp_proj : EnrichedFunctorCategory.projectiveFibrations
      (d.p ≫ sieveSubfunctorInclusion enrichedOneCat botSieve) :=
    M.fibrations_eq ▸ (fibrations _).comp_mem _ _ d.hp.1
      (M.fibrations_eq ▸ projectiveFibrations_sieveSubfunctorInclusion_bot)
  have hzero : HasLocalZeroLifts (robustVertexTopology enrichedOneCat trivialCompTop)
      ((diagramDegreeZeroRestriction enrichedOneCat).map
        (d.p ≫ sieveSubfunctorInclusion enrichedOneCat botSieve)) :=
    (hasLocalZeroLifts_iff_isLocallySurjective_enriched enrichedOneCat trivialCompTop M
      _ _ _ _ hp_proj).2 hls
  refine not_hasLocalZeroLifts_sieveSubfunctorInclusion_bot (fun x v ↦ ?_)
  refine GrothendieckTopology.superset_covering _ ?_ (hzero x v)
  intro y f ⟨l, hl⟩
  refine ⟨((diagramDegreeZeroRestriction enrichedOneCat).map d.p).app (op y) |>.app (op ⦋0⦌) l, ?_⟩
  have hcomp := congrArg (fun φ : _ ⟶ _ ↦ (φ.app (op y)).app (op ⦋0⦌) l)
    ((diagramDegreeZeroRestriction enrichedOneCat).map_comp d.p
      (sieveSubfunctorInclusion enrichedOneCat botSieve))
  exact hcomp.symm.trans hl

/-- Moving-topology positive control: under `indiscreteCompTop` (`⊤`), the EXACT SAME map
`sieveSubfunctorInclusion enrichedOneCat botSieve` becomes a diagram local weak equivalence. -/
theorem diagramLocalWeakEquivalences_sieveSubfunctorInclusion_bot_top :
    diagramLocalWeakEquivalences enrichedOneCat indiscreteCompTop
      (sieveSubfunctorInclusion enrichedOneCat botSieve) :=
  diagramLocalWeakEquivalences_sieveSubfunctorInclusion enrichedOneCat indiscreteCompTop trivial

/-- Moving-topology positive control: the EXACT SAME bifibrant edge `botReplacementArrow M` that
failed `strictDiagramLocalEdges enrichedOneCat trivialCompTop M` BELONGS to
`strictDiagramLocalEdges enrichedOneCat indiscreteCompTop M`. -/
theorem mem_strictDiagramLocalEdges_botReplacement_top
    (M : ProjectiveModel (OpCat enrichedOneCat) simplicialEnrichedTensors.{0}) :
    botReplacementArrow M ∈ strictDiagramLocalEdges enrichedOneCat indiscreteCompTop M := by
  let := M.model
  let d := botReplacementData M
  rw [botReplacementArrow, strictDiagramLocalEdges_strictBifibrantArrow_iff]
  have hp_weq : EnrichedFunctorCategory.diagramWeakEquivalences d.p :=
    M.weakEquivalences_eq ▸ d.hp.2
  have hp_loc : localEquivalences (robustVertexTopology enrichedOneCat indiscreteCompTop)
      ((diagramDegreeZeroRestriction enrichedOneCat).map d.p) :=
    diagramWeakEquivalences_le_localEquivalences
      (robustVertexTopology enrichedOneCat indiscreteCompTop)
      _ (fun x ↦ by
        rw [diagramDegreeZeroRestriction_map_app_enrichedOneCat]
        exact hp_weq (op (ofVertex x.unop)))
  change localEquivalences (robustVertexTopology enrichedOneCat indiscreteCompTop)
    ((diagramDegreeZeroRestriction enrichedOneCat).map
      (d.p ≫ sieveSubfunctorInclusion enrichedOneCat botSieve))
  rw [Functor.map_comp]
  exact (localEquivalences_hasTwoOutOfThreeProperty
    (robustVertexTopology enrichedOneCat indiscreteCompTop)).comp_mem
    _ _ hp_loc diagramLocalWeakEquivalences_sieveSubfunctorInclusion_bot_top

end

end HigherToposTheory.Examples.EnrichedSiteLocalClassIdentification
