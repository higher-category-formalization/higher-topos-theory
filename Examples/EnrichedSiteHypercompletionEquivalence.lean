module

import HigherToposTheory.Chapter6.EnrichedSiteLocalModel.HypercompletionEquivalence
import HigherToposTheory.Chapter1.KanComplexes
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter5.OrdinarySiftedCategories
import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-!
# End-to-end positive and negative controls for `EnrichedSiteLocalModel.HypercompletionEquivalence` (HTT Remark 6.5.2.15)

Exercises the complete unconditional assembly of
`HigherToposTheory.Chapter6.EnrichedSiteLocalModel.HypercompletionEquivalence` (HTT Remark
6.5.2.15, following `@Yonoha`'s route in
[`#4085#issuecomment-8164007239`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4085#issuecomment-8164007239),
[`#4085#issuecomment-8037664104`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4085#issuecomment-8037664104),
and
[`#4085#issuecomment-8044155732`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4085#issuecomment-8044155732)):

1. **Non-discrete locally Kan enriched site (`codiscSite`, `codiscTopology`)**:
   - Instantiates `canonicalProjectiveModel`, `mem_strictDiagramLocalEdges_iff_forall_isLocal`,
     `mem_strictDiagramLocalEdges_iff_invertedBy_hypercompleteSheafification_unconditional`,
     `exists_categoricalEquivalence_hypercompletion_enrichedLocalModel_of_projective`,
     `exists_categoricalEquivalence_hypercompletion_enrichedLocalModel`,
     `isInfinityTopos_diagramBifibrantNerve_localModel`, and
     `hypercompletion_diagramBifibrantNerve_localModel_eq_top`.
  - **Positive + negative contrast for `L a Θ`-inversion and `W`-locality saturation**: on
    `(codiscSite, codiscTopology)`, the free representable morphism `repYToRepX : repY ⟶ repX`
    is NOT a projective weak equivalence (`¬ diagramWeakEquivalences repYToRepX`), yet its edge
    `sLoc` in `strictDiagramBifibrantNerve codiscSite P` IS inverted by `Θ ≫ a ≫ L` and every
    `W`-local vertex is local for `sLoc` (via `mem_strictDiagramLocalEdges_iff_forall_isLocal`);
    by contrast, the canonical map `botToRepY : botDiag ⟶ repY` from the empty diagram is NOT a
    local weak equivalence, hence its edge `sNonLoc` is NOT inverted by `Θ ≫ a ≫ L` and fails
    `mem_strictDiagramLocalEdges_iff_forall_isLocal`.
2. **Genuinely non-locally-Kan base (`nonKanSite` with `Hom(src, tgt) = Δ[1]`, `nonKanTopology`)**:
   - Proves `¬ (Δ[1] : SSet.{0}).KanComplex` via an unfilled outer horn `Λ[2, 0] ⟶ Δ[1]`, hence
     `nonKanSite_not_locallyKan`.
   - Invokes the complete arbitrary-base theorem
     `exists_enrichedLocalProjectiveModel_hypercompletion nonKanSite nonKanTopology` and
     `exists_categoricalEquivalence_hypercompletion_arbitraryEnrichedSite` to produce a locally Kan
     Bergner fibrant replacement `r : nonKanSite ⟶ T_fib`, a categorical equivalence
     `diagramBifibrantNerve nonKanSite M ⟶ Shv(N(T_fib))^∧`, and a proof that
     `diagramBifibrantNerve nonKanSite M` is a hypercomplete `∞`-topos.
-/

open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra MorphismProperty
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory
  HigherToposTheory.EnrichedSiteLocalModel HigherToposTheory.HypercompletePresentation
  HigherToposTheory.LocalEquivalences HigherToposTheory.SiteSheaves
  HigherToposTheory.StrictSimplicialDiagrams
open HigherToposTheory.JoyalBergner (bergnerWeakEquivalences)
open LeanFormalizations.Quasicategories LeanFormalizations.Quasicategories.SimplicialComponents

namespace HigherToposTheory.Examples.EnrichedSiteHypercompletionEquivalence

/-- Indiscrete groupoid on `Bool`. -/
structure CodiscBool : Type 0 where
  val : Bool

instance : SmallCategory CodiscBool where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

instance : IsGroupoid CodiscBool where
  all_isIso {_ _} _ := ⟨PUnit.unit, rfl, rfl⟩

/-- Two objects `y`, `x` for the locally Kan enriched site `codiscSite`. -/
inductive CodiscObj : Type 0
  | y
  | x

/-- Two objects `src`, `tgt` for the non-locally-Kan simplicial category `nonKanSite`. -/
inductive NonKanObj : Type 0
  | src
  | tgt

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] kanQuillenModelCategory

private lemma isInitial_bot_obj {d : SimplexCategoryᵒᵖ} (z : (⊥_ SSet.{0}).obj d) : False := by
  let f : (⊥_ SSet.{0}) ⟶ (SimplicialObject.const (Type 0)).obj PEmpty := initial.to _
  exact (f.app d z).elim

private def botToAny (X : SSet.{0}) : (⊥_ SSet.{0}) ⟶ X :=
  { app := fun _ ↦ ↾fun z ↦ False.elim (isInitial_bot_obj z)
    naturality := fun _ _ _ ↦ by
      apply ConcreteCategory.hom_ext
      intro z
      exact False.elim (isInitial_bot_obj z) }

abbrev codiscHom : SSet.{0} := nerve CodiscBool

def codiscHomSpace : CodiscObj → CodiscObj → SSet.{0}
  | .y, .y => 𝟙_ SSet.{0}
  | .x, .x => 𝟙_ SSet.{0}
  | .y, .x => codiscHom
  | .x, .y => ⊥_ SSet.{0}

def codiscComp : ∀ a b c : CodiscObj,
    codiscHomSpace a b ⊗ codiscHomSpace b c ⟶ codiscHomSpace a c
  | .y, .y, .y => (λ_ _).hom
  | .y, .y, .x => (λ_ _).hom
  | .y, .x, .x => (ρ_ _).hom
  | .x, .x, .x => (λ_ _).hom
  | .x, .y, _ =>
      { app := fun _ ↦ ↾fun z ↦ False.elim (isInitial_bot_obj z.1)
        naturality := fun _ _ _ ↦ by
          apply ConcreteCategory.hom_ext; intro z; exact False.elim (isInitial_bot_obj z.1) }
  | .y, .x, .y =>
      { app := fun _ ↦ ↾fun z ↦ False.elim (isInitial_bot_obj z.2)
        naturality := fun _ _ _ ↦ by
          apply ConcreteCategory.hom_ext; intro z; exact False.elim (isInitial_bot_obj z.2) }
  | .x, .x, .y =>
      { app := fun _ ↦ ↾fun z ↦ False.elim (isInitial_bot_obj z.2)
        naturality := fun _ _ _ ↦ by
          apply ConcreteCategory.hom_ext; intro z; exact False.elim (isInitial_bot_obj z.2) }

def nonKanHomSpace : NonKanObj → NonKanObj → SSet.{0}
  | .src, .src => 𝟙_ SSet.{0}
  | .tgt, .tgt => 𝟙_ SSet.{0}
  | .src, .tgt => SSet.stdSimplex.obj (.mk 1)
  | .tgt, .src => ⊥_ SSet.{0}

def nonKanComp : ∀ a b c : NonKanObj,
    nonKanHomSpace a b ⊗ nonKanHomSpace b c ⟶ nonKanHomSpace a c
  | .src, .src, .src => (λ_ _).hom
  | .src, .src, .tgt => (λ_ _).hom
  | .src, .tgt, .tgt => (ρ_ _).hom
  | .tgt, .tgt, .tgt => (λ_ _).hom
  | .tgt, .src, _ =>
      { app := fun _ ↦ ↾fun z ↦ False.elim (isInitial_bot_obj z.1)
        naturality := fun _ _ _ ↦ by
          apply ConcreteCategory.hom_ext; intro z; exact False.elim (isInitial_bot_obj z.1) }
  | .src, .tgt, .src =>
      { app := fun _ ↦ ↾fun z ↦ False.elim (isInitial_bot_obj z.2)
        naturality := fun _ _ _ ↦ by
          apply ConcreteCategory.hom_ext; intro z; exact False.elim (isInitial_bot_obj z.2) }
  | .tgt, .tgt, .src =>
      { app := fun _ ↦ ↾fun z ↦ False.elim (isInitial_bot_obj z.2)
        naturality := fun _ _ _ ↦ by
          apply ConcreteCategory.hom_ext; intro z; exact False.elim (isInitial_bot_obj z.2) }

open scoped Simplicial SimplicialSelfEnrichment SSet.modelCategoryQuillen

private lemma horn_has_vertex (n : ℕ) (i : Fin (n + 2)) :
    stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i) ∈
      (Λ[n + 1, i] : (Δ[n + 1] : SSet.{0}).Subcomplex).obj (op ⦋0⦌) := by
  rw [mem_horn_iff_notMem_range]
  obtain ⟨j, hj⟩ : ∃ j : Fin (n + 2), j ≠ i := by
    by_cases h0 : (0 : Fin (n + 2)) = i
    · refine ⟨1, fun h ↦ ?_⟩
      have h1 := congrArg Fin.val (h.trans h0.symm)
      simp at h1
    · exact ⟨0, h0⟩
  refine ⟨j, hj, ?_⟩
  rintro ⟨k, hk⟩
  exact hj hk.symm

private theorem kanComplex_unit : (𝟙_ SSet.{0}).KanComplex := by
  have h : IsFibrant (𝟙_ SSet.{0}) :=
    (isFibrant_iff_of_isTerminal (𝟙 (𝟙_ SSet.{0})) isTerminalTensorUnit).2 inferInstance
  exact h

private theorem kanComplex_bot : (⊥_ SSet.{0}).KanComplex := by
  rw [kanComplex_iff_hornFilling]
  intro n i f
  exact False.elim (isInitial_bot_obj (f.app (op ⦋0⦌) ⟨_, horn_has_vertex n i⟩))

private theorem kanComplex_codiscHom : codiscHom.KanComplex :=
  kanComplex_nerve_of_isGroupoid CodiscBool

private theorem kanComplex_of_iso {X Y : SSet.{0}} (e : X ≅ Y) (hY : Y.KanComplex) :
    X.KanComplex := by
  have _ : IsFibrant Y := hY
  have hfib : Fibration (e.hom ≫ terminal.from Y) := inferInstance
  rw [terminal.hom_ext (e.hom ≫ terminal.from Y) (terminal.from X)] at hfib
  exact hfib

private def codiscEquivPUnit : CodiscBool ≌ Discrete PUnit.{1} where
  functor := { obj := fun _ ↦ ⟨PUnit.unit⟩, map := fun _ ↦ 𝟙 _ }
  inverse := { obj := fun _ ↦ ⟨false⟩, map := fun _ ↦ PUnit.unit }
  unitIso := NatIso.ofComponents (fun _ ↦ ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩) (fun _ ↦ rfl)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)

private def isTerminal_nerve_punit : IsTerminal (nerve (Discrete PUnit.{1})) :=
  IsTerminal.ofUniqueHom
    (fun _ ↦
      { app := fun _ ↦ ↾fun _ ↦
          ComposableArrows.mkOfObjOfMapSucc (fun _ ↦ ⟨PUnit.unit⟩) (fun _ ↦ 𝟙 _)
        naturality := fun _ _ _ ↦ by
          apply ConcreteCategory.hom_ext; intro _
          exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _) })
    (fun _ _ ↦ by
      apply SSet.hom_ext; intro _; apply ConcreteCategory.hom_ext; intro _
      exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _))

private theorem simplicialGeometricWeakEquivalences_codiscHom_to_unit :
    simplicialGeometricWeakEquivalences (isTerminalTensorUnit.from codiscHom) := by
  let e : nerve (Discrete PUnit.{1}) ≅ 𝟙_ SSet.{0} :=
    isTerminal_nerve_punit.uniqueUpToIso isTerminalTensorUnit
  have hnerve : simplicialGeometricWeakEquivalences (nerveMap codiscEquivPUnit.functor) :=
    simplicialGeometricWeakEquivalences_nerveMap_of_isEquivalence codiscEquivPUnit.functor
  have heq : isTerminalTensorUnit.from codiscHom =
      nerveMap codiscEquivPUnit.functor ≫ e.hom :=
    isTerminalTensorUnit.hom_ext _ _
  rw [heq]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ hnerve
    (simplicialGeometricWeakEquivalences.of_isIso e.hom)

/-! ### Part 1: Non-discrete locally Kan site `(codiscSite, codiscTopology)` -/

instance codiscEnriched : EnrichedCategory SSet.{0} CodiscObj where
  Hom := codiscHomSpace
  id a := by cases a <;> exact 𝟙 _
  comp := codiscComp
  id_comp a b := by
    cases a <;> cases b
    · exact isTerminalTensorUnit.hom_ext _ _
    · simp [codiscComp]
    · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
      exact False.elim (isInitial_bot_obj z)
    · exact isTerminalTensorUnit.hom_ext _ _
  comp_id a b := by
    cases a <;> cases b
    · exact isTerminalTensorUnit.hom_ext _ _
    · simp [codiscComp]
    · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
      exact False.elim (isInitial_bot_obj z)
    · exact isTerminalTensorUnit.hom_ext _ _
  assoc a b c d := by
    cases a <;> cases b <;> cases c <;> cases d <;>
      first
      | exact isTerminalTensorUnit.hom_ext _ _
      | (simp [codiscComp]; rfl)
      | (apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; rintro ⟨_, z₂, _⟩;
          exact False.elim (isInitial_bot_obj z₂))

/-- Non-discrete locally Kan enriched site with `Hom(y, x) = nerve CodiscBool`. -/
def codiscSite : SmallSimplicialCategory.{0} :=
  EnrichedCat.of SSet.{0} CodiscObj

instance codiscSite_locallyKan (a b : codiscSite) : (a ⟶[SSet.{0}] b).KanComplex := by
  cases a <;> cases b
  · exact kanComplex_unit
  · exact kanComplex_codiscHom
  · exact kanComplex_bot
  · exact kanComplex_unit

private def objY : vertexCategory codiscSite := CodiscObj.y

/-- Topology on `ComponentCategory codiscSite`: `y → x` covers `x`, only `⊤` covers `y`. -/
def codiscTopology : GrothendieckTopology (ComponentCategory.{0} codiscSite) where
  sieves a :=
    {R | ∀ u : (vertexToComponentFunctor codiscSite).obj objY ⟶ a, R.arrows u}
  top_mem' _ _ := trivial
  pullback_stable' _ _ _ f hR u := hR (u ≫ f)
  transitive' _ _ hR _ hS u := by
    have h1 := hS (hR u) (𝟙 _)
    simpa [Sieve.pullback_apply] using h1

private def repDiagram (a : codiscSite) :
    SimplicialDiagramCategory (EnrichedCat.of SSet.{0} codiscSiteᵒᵖ) :=
  (simplicialEnrichedTensors.freeEvaluation
    (C := EnrichedCat.of SSet.{0} codiscSiteᵒᵖ) (op a)).obj (𝟙_ SSet.{0})

private abbrev repX : SimplicialDiagramCategory (EnrichedCat.of SSet.{0} codiscSiteᵒᵖ) :=
  repDiagram CodiscObj.x

private abbrev repY : SimplicialDiagramCategory (EnrichedCat.of SSet.{0} codiscSiteᵒᵖ) :=
  repDiagram CodiscObj.y

private def botDiag : SimplicialDiagramCategory (EnrichedCat.of SSet.{0} codiscSiteᵒᵖ) :=
  (simplicialPresheafToDiagram codiscSite).obj
    ⟨SimplicialPresheaf.ofAction (fun _ ↦ ⊥_ SSet.{0})
      (fun _ _ ↦
        { app := fun _ ↦ ↾fun z ↦ False.elim (isInitial_bot_obj z.2)
          naturality := fun _ _ _ ↦ by
            apply ConcreteCategory.hom_ext; intro z; exact False.elim (isInitial_bot_obj z.2) })
      (fun _ ↦ by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
        exact False.elim (isInitial_bot_obj z))
      (fun _ _ _ ↦ by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
        exact False.elim (isInitial_bot_obj z.2.2))⟩

private def codiscTerminal : SimplicialDiagramCategory (EnrichedCat.of SSet.{0} codiscSiteᵒᵖ) :=
  (simplicialPresheafToDiagram codiscSite).obj
    ⟨SimplicialPresheaf.ofAction (fun _ ↦ 𝟙_ SSet.{0})
      (fun _ _ ↦ isTerminalTensorUnit.from _)
      (fun _ ↦ isTerminalTensorUnit.hom_ext _ _)
      (fun _ _ _ ↦ isTerminalTensorUnit.hom_ext _ _)⟩

private def codiscTerminalIsTerminal : IsTerminal codiscTerminal :=
  IsTerminal.ofUniqueHom
    (fun F ↦ EnrichedFunctorCategory.homOfOrdinaryComponents
      (fun _ ↦ isTerminalTensorUnit.from _)
      (fun x _ ↦ by
        apply ((ihom.adjunction (F.toEnrichedFunctor.obj x)).homEquiv _ _).symm.injective
        exact isTerminalTensorUnit.hom_ext _ _))
    (fun _ _ ↦ EnrichedFunctorCategory.ordinaryComponent_ext fun _ ↦
      isTerminalTensorUnit.hom_ext _ _)

private def repYToRepX : repY ⟶ repX :=
  ((simplicialEnrichedTensors.freeEvaluationAdjunction
    (C := EnrichedCat.of SSet.{0} codiscSiteᵒᵖ) (op CodiscObj.y)).homEquiv
      (𝟙_ SSet.{0}) repX).symm
      (SSet.const (X := 𝟙_ SSet.{0}) (Y := 𝟙_ SSet.{0} ⊗ codiscHom)
        (PUnit.unit, nerveEquiv.symm (⟨false⟩ : CodiscBool)))

private def botToRepY : botDiag ⟶ repY :=
  homOfOrdinaryComponents (fun x ↦ botToAny (repY.toEnrichedFunctor.obj x)) (fun x _ ↦ by
    apply ((ihom.adjunction (botDiag.toEnrichedFunctor.obj x)).homEquiv _ _).symm.injective
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
    exact False.elim (isInitial_bot_obj z.1))

private theorem repDiagram_projectively_bifibrant
    (P : ProjectiveModel (NativeCoherentOpposite.O codiscSite) simplicialEnrichedTensors.{0})
    (a : codiscSite) :
    letI := P.model
    IsCofibrant (repDiagram a) ∧ IsFibrant (repDiagram a) := by
  let _ : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{0} codiscSiteᵒᵖ)) :=
    P.model
  constructor
  · let F := simplicialEnrichedTensors.freeEvaluation
      (C := EnrichedCat.of SSet.{0} codiscSiteᵒᵖ) (op a)
    let adj := simplicialEnrichedTensors.freeEvaluationAdjunction
      (C := EnrichedCat.of SSet.{0} codiscSiteᵒᵖ) (op a)
    let _ : F.IsLeftAdjoint := adj.isLeftAdjoint
    have hinit : IsInitial (F.obj (⊥_ SSet.{0})) := initialIsInitial.isInitialObj F _
    change IsCofibrant (F.obj (𝟙_ SSet.{0}))
    rw [isCofibrant_iff_of_isInitial (F.map (initial.to (𝟙_ SSet.{0}))) hinit,
      cofibration_iff, ← trivialFibrations_llp]
    intro X Y p hp
    apply (adj.hasLiftingProperty_iff (initial.to (𝟙_ SSet.{0})) p).2
    have htriv : trivialFibrations SSet.{0} (EnrichedFunctorCategory.component p (op a)) :=
      ⟨(P.fibrations_eq ▸ hp.1) (op a), (P.weakEquivalences_eq ▸ hp.2) (op a)⟩
    rw [← cofibrations_rlp] at htriv
    exact htriv _ ((cofibration_iff _).1
      ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance))
  · rw [isFibrant_iff, fibration_iff, P.fibrations_eq]
    intro z
    have hval : ((repDiagram a).toEnrichedFunctor.obj z).KanComplex :=
      kanComplex_of_iso (λ_ (z.unop ⟶[SSet.{0}] a)) (codiscSite_locallyKan z.unop a)
    have hterm : IsTerminal ((⊤_ (SimplicialDiagramCategory
        (EnrichedCat.of SSet.{0} codiscSiteᵒᵖ))).toEnrichedFunctor.obj z) := by
      let (B : SSet.{0}) : (eCoyoneda SSet.{0} B).IsRightAdjoint :=
        (simplicialEnrichedTensors.tensorParameterAdjunction B).isRightAdjoint
      let _ : Enriched.HasConicalLimitsOfShape (Discrete PEmpty.{1}) SSet.{0} SSet.{0} :=
        ⟨fun _ ↦ {}⟩
      let _ := evaluation_preservesLimitsOfShape (V := SSet.{0})
        (C := EnrichedCat.of SSet.{0} codiscSiteᵒᵖ) (A := SSet.{0}) (J := Discrete PEmpty.{1}) z
      exact terminalIsTerminal.isTerminalObj (evaluation z) _
    exact (fibration_iff _).1 ((isFibrant_iff_of_isTerminal _ hterm).1 hval)

private theorem botDiag_projectively_bifibrant
    (P : ProjectiveModel (NativeCoherentOpposite.O codiscSite) simplicialEnrichedTensors.{0}) :
    letI := P.model
    IsCofibrant botDiag ∧ IsFibrant botDiag := by
  let _ : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{0} codiscSiteᵒᵖ)) :=
    P.model
  have hinit : IsInitial botDiag :=
    IsInitial.ofUniqueHom
      (fun F ↦ homOfOrdinaryComponents (fun x ↦ botToAny (F.toEnrichedFunctor.obj x)) (fun x _ ↦ by
        apply ((ihom.adjunction (botDiag.toEnrichedFunctor.obj x)).homEquiv _ _).symm.injective
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
        exact False.elim (isInitial_bot_obj z.1)))
      (fun _ _ ↦ ordinaryComponent_ext fun _ ↦ by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
        exact False.elim (isInitial_bot_obj z))
  constructor
  · rw [isCofibrant_iff_of_isInitial (𝟙 botDiag) hinit]
    infer_instance
  · rw [isFibrant_iff, fibration_iff, P.fibrations_eq]
    intro z
    have hterm : IsTerminal ((⊤_ (SimplicialDiagramCategory
        (EnrichedCat.of SSet.{0} codiscSiteᵒᵖ))).toEnrichedFunctor.obj z) := by
      let (B : SSet.{0}) : (eCoyoneda SSet.{0} B).IsRightAdjoint :=
        (simplicialEnrichedTensors.tensorParameterAdjunction B).isRightAdjoint
      let _ : Enriched.HasConicalLimitsOfShape (Discrete PEmpty.{1}) SSet.{0} SSet.{0} :=
        ⟨fun _ ↦ {}⟩
      let _ := evaluation_preservesLimitsOfShape (V := SSet.{0})
        (C := EnrichedCat.of SSet.{0} codiscSiteᵒᵖ) (A := SSet.{0}) (J := Discrete PEmpty.{1}) z
      exact terminalIsTerminal.isTerminalObj (evaluation z) _
    exact (fibration_iff _).1 ((isFibrant_iff_of_isTerminal _ hterm).1 kanComplex_bot)

private theorem repYToRepX_local_not_projective :
    diagramLocalWeakEquivalences codiscSite codiscTopology repYToRepX ∧
      ¬ EnrichedFunctorCategory.diagramWeakEquivalences repYToRepX := by
  constructor
  · have hRY : diagramLocalWeakEquivalences codiscSite codiscTopology
        (codiscTerminalIsTerminal.from repY) := by
      let E := (simplicialDiagramToPresheaf codiscSite).obj repY
      let D := (simplicialDiagramToPresheaf codiscSite).obj codiscTerminal
      let p : E ⟶ D := (simplicialDiagramToPresheaf codiscSite).map
        (codiscTerminalIsTerminal.from repY)
      have hKanE (a : codiscSite) : (E.presheaf.value a).KanComplex :=
        kanComplex_of_iso (λ_ (a ⟶[SSet.{0}] CodiscObj.y)) (codiscSite_locallyKan a CodiscObj.y)
      have hKanD (a : codiscSite) : (D.presheaf.value a).KanComplex := kanComplex_unit
      have hFib : SimplicialPresheafDiagram.projectiveFibrations codiscSite p := by
        intro a
        have hK : IsFibrant (E.presheaf.value a) := hKanE a
        have _ : Fibration (SimplicialPresheafDiagram.component p a) :=
          (isFibrant_iff_of_isTerminal (SimplicialPresheafDiagram.component p a)
            isTerminalTensorUnit).1 hK
        exact (SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance
      change enrichedLocalWeakEquivalences codiscSite codiscTopology p
      rw [enrichedLocalWeakEquivalences_iff_sieveImage_mem codiscSite codiscTopology p
        hKanE hKanD hFib]
      intro a n u v _ w
      let aV : vertexCategory codiscSite := a
      obtain ⟨f, rfl⟩ := (vertexToComponentFunctor codiscSite).map_surjective
        (X := objY) (Y := aV) w
      rw [mem_sieveImage_iff]
      refine ⟨f, rfl, ?_⟩
      have hEyTerm : IsTerminal (E.presheaf.value CodiscObj.y) :=
        isTerminalTensorUnit.ofIso (λ_ (𝟙_ SSet.{0})).symm
      exact ⟨hEyTerm.from _, hEyTerm.hom_ext _ _, isTerminalTensorUnit.hom_ext _ _⟩
    have hRX : diagramLocalWeakEquivalences codiscSite codiscTopology
        (codiscTerminalIsTerminal.from repX) := by
      apply diagramWeakEquivalences_le_diagramLocalWeakEquivalences
      intro z
      have hcomp : component (codiscTerminalIsTerminal.from repX) z =
          (λ_ (z.unop ⟶[SSet.{0}] CodiscObj.x)).hom ≫
            isTerminalTensorUnit.from (z.unop ⟶[SSet.{0}] CodiscObj.x) :=
        isTerminalTensorUnit.hom_ext _ _
      have h1 : simplicialGeometricWeakEquivalences
          (isTerminalTensorUnit.from (z.unop ⟶[SSet.{0}] CodiscObj.x)) := by
        cases z.unop
        · exact simplicialGeometricWeakEquivalences_codiscHom_to_unit
        · change simplicialGeometricWeakEquivalences (isTerminalTensorUnit.from (𝟙_ SSet.{0}))
          rw [isTerminalTensorUnit.hom_ext (isTerminalTensorUnit.from (𝟙_ SSet.{0})) (𝟙 _)]
          exact simplicialGeometricWeakEquivalences.of_isIso _
      rw [hcomp]
      exact simplicialGeometricWeakEquivalences.comp_mem _ _
        (simplicialGeometricWeakEquivalences.of_isIso _) h1
    obtain ⟨M, _, _, _, _, _, hwM, _⟩ :=
      exists_simplicialDiagramLocalProjectiveSimplicialModel codiscSite codiscTopology
    let _ : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{0} codiscSiteᵒᵖ)) := M
    have _ : WeakEquivalence (codiscTerminalIsTerminal.from repY) :=
      (weakEquivalence_iff _).2 (hwM.symm ▸ hRY)
    have _ : WeakEquivalence (codiscTerminalIsTerminal.from repX) :=
      (weakEquivalence_iff _).2 (hwM.symm ▸ hRX)
    have hfac : repYToRepX ≫ codiscTerminalIsTerminal.from repX =
        codiscTerminalIsTerminal.from repY := codiscTerminalIsTerminal.hom_ext _ _
    have h3 : WeakEquivalence repYToRepX := weakEquivalence_of_postcomp_of_fac hfac
    exact hwM ▸ (weakEquivalence_iff _).1 h3
  · intro hproj
    have hx := hproj (op CodiscObj.x)
    have hiso : IsIso (π₀Functor.map (component repYToRepX (op CodiscObj.x))) :=
      simplicialGeometricWeakEquivalences_invertedBy_components _ hx
    have hbij := (isIso_iff_bijective _).1 hiso
    obtain ⟨c, -⟩ := hbij.2 (π₀.mk (X := (repX.toEnrichedFunctor.obj (op CodiscObj.x)))
      (PUnit.unit, PUnit.unit))
    obtain ⟨z, -⟩ := π₀.mk_surjective c
    exact isInitial_bot_obj z.2

private theorem botToRepY_not_local :
    ¬ diagramLocalWeakEquivalences codiscSite codiscTopology botToRepY := by
  intro hLoc
  let E := (simplicialDiagramToPresheaf codiscSite).obj botDiag
  let D := (simplicialDiagramToPresheaf codiscSite).obj repY
  let p : E ⟶ D := (simplicialDiagramToPresheaf codiscSite).map botToRepY
  have hKanE (a : codiscSite) : (E.presheaf.value a).KanComplex := kanComplex_bot
  have hKanD (a : codiscSite) : (D.presheaf.value a).KanComplex :=
    kanComplex_of_iso (λ_ (a ⟶[SSet.{0}] CodiscObj.y)) (codiscSite_locallyKan a CodiscObj.y)
  have hFib : SimplicialPresheafDiagram.projectiveFibrations codiscSite p := by
    intro a _ _ _ hJ
    rw [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hJ
    rcases hJ with ⟨n, ⟨i⟩⟩
    refine ⟨fun {top _} _ ↦ ?_⟩
    exact False.elim (isInitial_bot_obj (top.app (op ⦋0⦌) ⟨_, horn_has_vertex n i⟩))
  have hSieve := (enrichedLocalWeakEquivalences_iff_sieveImage_mem codiscSite codiscTopology p
    hKanE hKanD hFib).1 hLoc
  let u0 : (∂Δ[0] : SSet.{0}) ⟶ E.presheaf.value CodiscObj.y :=
    { app := fun _ ↦ ↾fun ⟨_, h⟩ ↦ False.elim (by rw [SSet.boundary_zero] at h; exact h)
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext; intro ⟨_, h⟩
        exact False.elim (by rw [SSet.boundary_zero] at h; exact h) }
  let v0 : (Δ[0] : SSet.{0}) ⟶ D.presheaf.value CodiscObj.y :=
    isTerminalTensorUnit.from (Δ[0] : SSet.{0}) ≫ (λ_ (𝟙_ SSet.{0})).inv
  have hSq : (∂Δ[0]).ι ≫ v0 = u0 ≫ SimplicialPresheafDiagram.component p CodiscObj.y := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro ⟨_, h⟩
    exact False.elim (by rw [SSet.boundary_zero] at h; exact h)
  have hMem := hSieve CodiscObj.y 0 u0 v0 hSq (𝟙 _)
  rw [mem_sieveImage_iff] at hMem
  obtain ⟨_, _, ⟨l, _, _⟩⟩ := hMem
  exact isInitial_bot_obj (l.app (op ⦋0⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))

/-- **Positive + negative contrast 1 (locally Kan enriched site)**:
on `(codiscSite, codiscTopology)`, establishes:
- the unconditional hypercompletion equivalence `N(A°) ≃ Shv(N(codiscSite))^∧` compatible with `Θ`,
- `IsInfinityTopos (diagramBifibrantNerve codiscSite M)` and `hypercompletion = ⊤`,
- for ANY sheafification reflector `a` and hypercompletion reflector `L`, the local-not-projective
  edge `repYToRepX` IS inverted by `Θ ≫ a ≫ L`, whereas the non-local edge `botToRepY` is NOT
  inverted by `Θ ≫ a ≫ L`! -/
theorem codiscSite_hypercompletion_and_LaTheta_contrast
    {a : presheaves (simplicialNerveFunctor.obj codiscSite) ⟶
      (sheavesOnSite (enrichedNerveTopology codiscSite codiscTopology) : SSet.{1})}
    (ha : IsQuasicategoryLeftAdjoint a
      (sheavesOnSite (enrichedNerveTopology codiscSite codiscTopology)).ι)
    {L : (sheavesOnSite (enrichedNerveTopology codiscSite codiscTopology) : SSet.{1}) ⟶
      (hypercompletion
        (sheavesOnSite (enrichedNerveTopology codiscSite codiscTopology) : SSet.{1}) : SSet.{1})}
    (hL : IsQuasicategoryLeftAdjoint L
      (hypercompletion
        (sheavesOnSite (enrichedNerveTopology codiscSite codiscTopology) : SSet.{1})).ι) :
    let P := canonicalProjectiveModel codiscSite
    let hY := repDiagram_projectively_bifibrant P CodiscObj.y
    let hX := repDiagram_projectively_bifibrant P CodiscObj.x
    let hBot := botDiag_projectively_bifibrant P
    let sLoc := strictBifibrantArrow codiscSite P hY.1 hY.2 hX.1 hX.2 repYToRepX
    let sNonLoc := strictBifibrantArrow codiscSite P hBot.1 hBot.2 hY.1 hY.2 botToRepY
    let _ : (strictDiagramBifibrantNerve codiscSite P).Quasicategory :=
      diagramBifibrantNerve_quasicategory_projective codiscSite P.model
        P.fibrations_eq P.weakEquivalences_eq
    (sLoc ∈ invertedArrows (strictPrestackComparison codiscSite P ≫ a ≫ L)) ∧
    (∀ z : (strictDiagramBifibrantNerve codiscSite P) _⦋0⦌,
      IsLocal (strictDiagramLocalEdges codiscSite codiscTopology P) z →
        IsEquivalenceEdge (representedEdge z sLoc)) ∧
    (¬ EnrichedFunctorCategory.diagramWeakEquivalences repYToRepX) ∧
    (sNonLoc ∉ invertedArrows (strictPrestackComparison codiscSite P ≫ a ≫ L)) ∧
    (¬ ∀ z : (strictDiagramBifibrantNerve codiscSite P) _⦋0⦌,
      IsLocal (strictDiagramLocalEdges codiscSite codiscTopology P) z →
        IsEquivalenceEdge (representedEdge z sNonLoc)) ∧
    ∃ (M : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{0} codiscSiteᵒᵖ)))
      (F : diagramBifibrantNerve codiscSite M ⟶
        (hypercompletion
          (sheavesOnSite (enrichedNerveTopology codiscSite codiscTopology) : SSet.{1}) : SSet.{1})),
      SSet.categoricalEquivalences F ∧
      IsInfinityTopos.{0, 1} (diagramBifibrantNerve codiscSite M) ∧
      hypercompletion (diagramBifibrantNerve codiscSite M) = ⊤ := by
  let P := canonicalProjectiveModel codiscSite
  let _ : (strictDiagramBifibrantNerve codiscSite P).Quasicategory :=
    diagramBifibrantNerve_quasicategory_projective codiscSite P.model
      P.fibrations_eq P.weakEquivalences_eq
  let hY := repDiagram_projectively_bifibrant P CodiscObj.y
  let hX := repDiagram_projectively_bifibrant P CodiscObj.x
  let hBot := botDiag_projectively_bifibrant P
  let sLoc := strictBifibrantArrow codiscSite P hY.1 hY.2 hX.1 hX.2 repYToRepX
  let sNonLoc := strictBifibrantArrow codiscSite P hBot.1 hBot.2 hY.1 hY.2 botToRepY
  have hsLoc : sLoc ∈ strictDiagramLocalEdges codiscSite codiscTopology P := by
    rw [strictDiagramLocalEdges_strictBifibrantArrow_iff]
    exact repYToRepX_local_not_projective.1
  have hsNonLoc : sNonLoc ∉ strictDiagramLocalEdges codiscSite codiscTopology P := by
    rw [strictDiagramLocalEdges_strictBifibrantArrow_iff]
    exact botToRepY_not_local
  refine ⟨(mem_strictDiagramLocalEdges_iff_invertedBy_hypercompleteSheafification_unconditional
      codiscSite codiscTopology P ha hL sLoc).1 hsLoc,
    (mem_strictDiagramLocalEdges_iff_forall_isLocal codiscSite codiscTopology P sLoc).1 hsLoc,
    repYToRepX_local_not_projective.2,
    fun h ↦ hsNonLoc ((mem_strictDiagramLocalEdges_iff_invertedBy_hypercompleteSheafification_unconditional
      codiscSite codiscTopology P ha hL sNonLoc).2 h),
    fun h ↦ hsNonLoc ((mem_strictDiagramLocalEdges_iff_forall_isLocal
      codiscSite codiscTopology P sNonLoc).2 h), ?_⟩
  obtain ⟨M, _, _, _, _, hMcof, hMw, _⟩ :=
    exists_simplicialDiagramLocalProjectiveSimplicialModel codiscSite codiscTopology
  obtain ⟨F, -, hF⟩ :=
    exists_categoricalEquivalence_hypercompletion_enrichedLocalModel_of_projective
      codiscSite codiscTopology M P hMcof hMw
  have _ := exists_categoricalEquivalence_hypercompletion_enrichedLocalModel
    codiscSite codiscTopology M hMcof hMw
  exact ⟨M, F, hF,
    isInfinityTopos_diagramBifibrantNerve_localModel codiscSite codiscTopology M hMcof hMw,
    hypercompletion_diagramBifibrantNerve_localModel_eq_top codiscSite codiscTopology M hMcof hMw⟩

/-! ### Part 2: Genuinely non-locally-Kan base `(nonKanSite, nonKanTopology)` -/

private theorem not_kanComplex_stdSimplex_one : ¬ (Δ[1] : SSet.{0}).KanComplex := by
  intro hKan
  let hornMap : (Λ[2, 0] : SSet.{0}) ⟶ (Δ[1] : SSet.{0}) :=
    { app := fun m ↦ ↾fun ⟨s, hs⟩ ↦
        stdSimplex.objEquiv.symm
          (SimplexCategory.Hom.mk
            { toFun := fun k ↦ if stdSimplex.asOrderHom s k = 1 then 1 else 0
              monotone' := fun a b hab ↦ by
                dsimp only
                split_ifs with ha hb hb
                · exact le_rfl
                · exfalso
                  have hle : (1 : Fin 3) ≤ stdSimplex.asOrderHom s b :=
                    ha ▸ (stdSimplex.asOrderHom s).monotone hab
                  have hsb2 : stdSimplex.asOrderHom s b = 2 := by
                    generalize hsb : stdSimplex.asOrderHom s b = v at hle hb ⊢
                    fin_cases v
                    · exact absurd hle (by decide)
                    · exact absurd rfl hb
                    · rfl
                  apply hs
                  rw [Set.eq_univ_iff_forall]
                  intro j
                  fin_cases j
                  · exact Or.inr rfl
                  · exact Or.inl ⟨a, ha⟩
                  · exact Or.inl ⟨b, hsb2⟩
                · exact Fin.zero_le _
                · exact le_rfl })
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext
        intro ⟨s, hs⟩
        apply stdSimplex.objEquiv.injective
        ext k; rfl }
  obtain ⟨filler, hfill⟩ := (kanComplex_iff_hornFilling (Δ[1] : SSet.{0})).1 hKan 1 0 hornMap
  let id2 : (Δ[2] : SSet.{0}).obj (op ⦋2⦌) := stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)
  let f : Fin 3 →o Fin 2 := stdSimplex.asOrderHom (filler.app (op ⦋2⦌) id2)
  let c1 : ⦋0⦌ ⟶ ⦋2⦌ := SimplexCategory.const ⦋0⦌ ⦋2⦌ (1 : Fin 3)
  let c2 : ⦋0⦌ ⟶ ⦋2⦌ := SimplexCategory.const ⦋0⦌ ⦋2⦌ (2 : Fin 3)
  let v₁ : (Δ[2] : SSet.{0}).obj (op ⦋0⦌) := stdSimplex.objEquiv.symm c1
  let v₂ : (Δ[2] : SSet.{0}).obj (op ⦋0⦌) := stdSimplex.objEquiv.symm c2
  have hv₁ : v₁ ∈ (Λ[2, 0] : (Δ[2] : SSet.{0}).Subcomplex).obj (op ⦋0⦌) := by
    rw [SSet.horn_obj_zero 0 (0 : Fin 3)]; trivial
  have hv₂ : v₂ ∈ (Λ[2, 0] : (Δ[2] : SSet.{0}).Subcomplex).obj (op ⦋0⦌) := by
    rw [SSet.horn_obj_zero 0 (0 : Fin 3)]; trivial
  have h1 : f 1 = 1 := by
    have hnat' := congrArg (fun x ↦ stdSimplex.asOrderHom x 0)
      (congrArg (fun m ↦ m.app (op ⦋0⦌) ⟨v₁, hv₁⟩) hfill)
    have hmap : stdSimplex.asOrderHom (filler.app (op ⦋0⦌) v₁) 0 = f 1 :=
      congrArg (fun g ↦ stdSimplex.asOrderHom (g id2) 0) (filler.naturality c1.op)
    have hrhs : stdSimplex.asOrderHom (hornMap.app (op ⦋0⦌) ⟨v₁, hv₁⟩) 0 = 1 := by
      change (if stdSimplex.asOrderHom v₁ 0 = 1 then (1 : Fin 2) else 0) = 1
      have : stdSimplex.asOrderHom v₁ 0 = 1 := rfl
      simp [this]
    exact hmap.symm.trans (hnat'.trans hrhs)
  have h2 : f 2 = 0 := by
    have hnat' := congrArg (fun x ↦ stdSimplex.asOrderHom x 0)
      (congrArg (fun m ↦ m.app (op ⦋0⦌) ⟨v₂, hv₂⟩) hfill)
    have hmap : stdSimplex.asOrderHom (filler.app (op ⦋0⦌) v₂) 0 = f 2 :=
      congrArg (fun g ↦ stdSimplex.asOrderHom (g id2) 0) (filler.naturality c2.op)
    have hrhs : stdSimplex.asOrderHom (hornMap.app (op ⦋0⦌) ⟨v₂, hv₂⟩) 0 = 0 := by
      change (if stdSimplex.asOrderHom v₂ 0 = 1 then (1 : Fin 2) else 0) = 0
      have : stdSimplex.asOrderHom v₂ 0 = 2 := rfl
      simp [this]
    exact hmap.symm.trans (hnat'.trans hrhs)
  have hle : f 1 ≤ f 2 := f.monotone (by decide : (1 : Fin 3) ≤ 2)
  rw [h1, h2] at hle
  exact absurd hle (by decide)

instance nonKanEnriched : EnrichedCategory SSet.{0} NonKanObj where
  Hom := nonKanHomSpace
  id a := by cases a <;> exact 𝟙 _
  comp := nonKanComp
  id_comp a b := by
    cases a <;> cases b
    · exact isTerminalTensorUnit.hom_ext _ _
    · simp [nonKanComp]
    · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
      exact False.elim (isInitial_bot_obj z)
    · exact isTerminalTensorUnit.hom_ext _ _
  comp_id a b := by
    cases a <;> cases b
    · exact isTerminalTensorUnit.hom_ext _ _
    · simp [nonKanComp]
    · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
      exact False.elim (isInitial_bot_obj z)
    · exact isTerminalTensorUnit.hom_ext _ _
  assoc a b c d := by
    cases a <;> cases b <;> cases c <;> cases d <;>
      first
      | exact isTerminalTensorUnit.hom_ext _ _
      | (simp [nonKanComp]; rfl)
      | (apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; rintro ⟨_, z₂, _⟩;
          exact False.elim (isInitial_bot_obj z₂))

/-- A genuinely non-locally-Kan small simplicial category with `Hom(src, tgt) = Δ[1]`. -/
def nonKanSite : SmallSimplicialCategory.{0} :=
  EnrichedCat.of SSet.{0} NonKanObj

/-- `nonKanSite` is NOT locally Kan. -/
theorem nonKanSite_not_locallyKan :
    ¬ ∀ x y : nonKanSite, (x ⟶[SSet.{0}] y).KanComplex := fun h ↦
  not_kanComplex_stdSimplex_one (h NonKanObj.src NonKanObj.tgt)

/-- Non-trivial Grothendieck topology on `ComponentCategory nonKanSite`: `src → tgt` covers `tgt`,
and only the maximal sieve covers `src`. -/
def nonKanTopology : GrothendieckTopology (ComponentCategory.{0} nonKanSite) where
  sieves a :=
    {R | ∀ u : (vertexToComponentFunctor nonKanSite).obj
        (NonKanObj.src : vertexCategory nonKanSite) ⟶ a, R.arrows u}
  top_mem' _ _ := trivial
  pullback_stable' _ _ _ f hR u := hR (u ≫ f)
  transitive' _ _ hR _ hS u := by
    have h1 := hS (hR u) (𝟙 _)
    simpa [Sieve.pullback_apply] using h1

/-- **Positive witness 2 (complete arbitrary-base HTT Remark 6.5.2.15 on a non-locally-Kan site)**:
on `(nonKanSite, nonKanTopology)` where `nonKanSite` is genuinely NOT locally Kan,
`exists_enrichedLocalProjectiveModel_hypercompletion` unconditionally delivers a left-proper,
combinatorial, simplicial local projective model structure `M`, a locally Kan Bergner fibrant
replacement `r : nonKanSite ⟶ T_fib`, a categorical equivalence
`diagramBifibrantNerve nonKanSite M ⟶ Shv(N(T_fib))^∧`, and a proof that
`diagramBifibrantNerve nonKanSite M` is a hypercomplete `∞`-topos. -/
theorem nonKanSite_complete_remark_6_5_2_15_witness :
    (¬ ∀ x y : nonKanSite, (x ⟶[SSet.{0}] y).KanComplex) ∧
    ∃ M : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{0} nonKanSiteᵒᵖ)),
      (letI := M; IsLeftProper (SimplicialDiagramCategory (EnrichedCat.of SSet.{0} nonKanSiteᵒᵖ))) ∧
      (letI := M; IsCombinatorialModelCategory.{0}
        (SimplicialDiagramCategory (EnrichedCat.of SSet.{0} nonKanSiteᵒᵖ))) ∧
      (letI := M; IsSimplicialModelCategory.{0}
        (SimplicialDiagramCategory (EnrichedCat.of SSet.{0} nonKanSiteᵒᵖ))) ∧
      (∃ (T_fib : SmallSimplicialCategory.{0}) (r : nonKanSite ⟶ T_fib)
          (hr : bergnerWeakEquivalences r)
          (hKan : ∀ x y : T_fib, (x ⟶[SSet.{0}] y).KanComplex),
        letI : ∀ x y : T_fib, (x ⟶[SSet.{0}] y).KanComplex := hKan
        let τ_fib := transportTopology (componentCategoryEquivOfBergner r hr) nonKanTopology
        ∃ F : diagramBifibrantNerve nonKanSite M ⟶
            (hypercompletion (sheavesOnSite (enrichedNerveTopology T_fib τ_fib) : SSet.{1}) :
              SSet.{1}),
          SSet.categoricalEquivalences F) ∧
      IsInfinityTopos.{0, 1} (diagramBifibrantNerve nonKanSite M) ∧
      hypercompletion (diagramBifibrantNerve nonKanSite M) = ⊤ := by
  refine ⟨nonKanSite_not_locallyKan, ?_⟩
  obtain ⟨M, hLP, hComb, hSM, hMcof, hMw, -, hTop, hHyp⟩ :=
    exists_enrichedLocalProjectiveModel_hypercompletion nonKanSite nonKanTopology
  exact ⟨M, hLP, hComb, hSM,
    exists_categoricalEquivalence_hypercompletion_arbitraryEnrichedSite
      nonKanSite nonKanTopology M hMcof hMw,
    hTop, hHyp⟩

end

end HigherToposTheory.Examples.EnrichedSiteHypercompletionEquivalence
