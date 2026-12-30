module

import all Examples.CombinatorialModelCategory
import HigherToposTheory.Chapter1.EnrichedModelCategories
import HigherToposTheory.Chapter2.HomotopicMorphisms
import all HigherToposTheory.Chapter3.EnrichedModel.OrdinaryEnrichedDiagrams
import HigherToposTheory.Chapter4.DiagramModelStructureComparison

/-!
# The two model structures on parallel pairs of simplicial sets

Let `C` be the category `0 ⇉ 1`. The terminal diagram `Δ⁰ ⇉ Δ⁰` of simplicial sets is bifibrant for
the injective model structure. It is not cofibrant for the projective model structure: the two
points of the nerve of the walking isomorphism give a diagram `Δ⁰ ⇉ coherentIso` which is a
projective trivial fibration over the terminal diagram and has no section. So the nerves of the
bifibrant diagrams of the two structures are different, but they are equivalent, compatibly with
evaluation.
-/

open CategoryTheory EnrichedCategory HigherToposTheory HomotopicalAlgebra Limits
open MonoidalCategory Opposite SSet
open HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.SplitUniverseQuillen
open HigherToposTheory.SplitUniverseQuillen.ObjectPresentation
open scoped Simplicial MonoidalClosed

namespace HigherToposTheoryExamples

noncomputable section

-- The enrichment used here is the one by internal homs.
attribute [-instance] CategoryTheory.Enriched.Functor.instEnrichedCategoryFunctorType
attribute [-instance] SimplicialObject.instEnrichedCategorySSet

private local instance (priority := high) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf _

private local instance : ModelCategory SSet.{0} := kanQuillenModelCategory
private local instance : IsMonoidalModelCategory SSet.{0} := kanQuillen_isMonoidalModelCategory

private abbrev Pair := UnitCopower.Index SSet.{0} WalkingParallelPair

private abbrev Diagrams := EnrichedFunctorCategory SSet.{0} Pair SSet.{0}

private theorem spaces_isSimplicial : IsSimplicialModelCategory.{0} SSet.{0} :=
  isEnrichedModelCategory_iff_isSimplicialModelCategory.1 isEnrichedModelCategory_self

private def twoPoints : WalkingParallelPair ⥤ SSet.{0} :=
  parallelPair (yonedaEquiv.symm coherentIso.x₀ : Δ[0] ⟶ coherentIso)
    (yonedaEquiv.symm coherentIso.x₁)

private def constant (X : SSet.{0}) : WalkingParallelPair ⥤ SSet.{0} :=
  (Functor.const _).obj X

private abbrev enrich : (WalkingParallelPair ⥤ SSet.{0}) ⥤ Diagrams :=
  UnitCopower.enrichDiagrams SSet.{0}

private instance : enrich.IsEquivalence :=
  (UnitCopower.diagramEquivalence SSet.{0}
    (C := WalkingParallelPair) (A := SSet.{0})).isEquivalence_functor

private theorem componentwise_enrich {F G : WalkingParallelPair ⥤ SSet.{0}} (α : F ⟶ G)
    (Q : MorphismProperty SSet.{0}) (h : ∀ x, Q (α.app x)) :
    (componentwise Q : MorphismProperty Diagrams) (enrich.map α) := by
  intro x
  let x₀ : WalkingParallelPair := x
  change Q (EnrichedFunctorCategory.component (UnitCopower.enrichNatTrans SSet.{0} α)
    (UnitCopower.indexObj SSet.{0} x₀))
  rw [UnitCopower.component_enrichNatTrans]
  exact h x

/-- The diagram `Δ⁰ ⇉ Δ⁰`. -/
private abbrev point : Diagrams := enrich.obj (constant Δ[0])

private def pointIsTerminal : IsTerminal point :=
  IsTerminal.isTerminalObj enrich _ (IsTerminal.ofUniqueHom
    (fun _ ↦ { app := fun _ ↦ stdSimplex.isTerminalObj₀.from _
               naturality := fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _ })
    fun _ _ ↦ NatTrans.ext (funext fun _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _))

private def emptyIsInitial : IsInitial (enrich.obj (constant (⊥_ SSet.{0}))) :=
  IsInitial.isInitialObj enrich _ (IsInitial.ofUniqueHom
    (fun _ ↦ { app := fun _ ↦ initialIsInitial.to _
               naturality := fun _ _ _ ↦ initialIsInitial.hom_ext _ _ })
    fun _ _ ↦ NatTrans.ext (funext fun _ ↦ initialIsInitial.hom_ext _ _))

private def fromEmpty : enrich.obj (constant (⊥_ SSet.{0})) ⟶ point :=
  enrich.map ((Functor.const _).map (initial.to _))

private theorem fromEmpty_mem :
    (injectiveCofibrations : MorphismProperty Diagrams) fromEmpty :=
  componentwise_enrich _ _ fun _ ↦
    (cofibration_iff _).1 ((SSet.modelCategoryQuillen.cofibration_iff _).2
      (inferInstanceAs (Mono (initial.to (Δ[0] : SSet.{0})))))

private def collapse : twoPoints ⟶ constant Δ[0] where
  app _ := stdSimplex.isTerminalObj₀.from _
  naturality _ _ _ := stdSimplex.isTerminalObj₀.hom_ext _ _

private abbrev toPoint : enrich.obj twoPoints ⟶ point := enrich.map collapse

private theorem toPoint_mem :
    (projectiveFibrations ⊓ EnrichedFunctorCategory.diagramWeakEquivalences :
      MorphismProperty Diagrams) toPoint := by
  have key (x : WalkingParallelPair) :
      Fibration (collapse.app x) ∧ WeakEquivalence (collapse.app x) := by
    cases x
    · have : IsIso (collapse.app .zero) := ⟨𝟙 _, stdSimplex.isTerminalObj₀.hom_ext _ _,
        stdSimplex.isTerminalObj₀.hom_ext _ _⟩
      exact ⟨inferInstance, inferInstance⟩
    · exact ⟨(isFibrant_iff_of_isTerminal (X := coherentIso) _ stdSimplex.isTerminalObj₀).1
        coherentIso_kanComplex, ⟨coherentIso_isWeaklyContractible⟩⟩
  exact ⟨componentwise_enrich _ _ fun x ↦ (key x).1.mem,
    componentwise_enrich _ _ fun x ↦ (key x).2.mem⟩

private theorem no_section (σ : point ⟶ enrich.obj twoPoints) : False := by
  let τ : constant Δ[0] ⟶ twoPoints := enrich.preimage σ
  have h₀ := τ.naturality WalkingParallelPairHom.left
  have h₁ := τ.naturality WalkingParallelPairHom.right
  have hτ : τ.app WalkingParallelPair.zero = 𝟙 Δ[0] := stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hτ] at h₀ h₁
  exact coherentIso_x₀_ne_x₁ (yonedaEquiv.symm.injective ((Category.id_comp _).symm.trans
    (h₀.symm.trans (h₁.trans (Category.id_comp _)))))

/-- For simplicial sets indexed by a parallel pair, the terminal diagram is bifibrant for the
injective model structure but not for the projective one. The nerves of the two categories of
bifibrant diagrams are equivalent, compatibly with evaluation along every map `S ⟶ N(C)`. -/
example : ∃ (P I : ModelCategory Diagrams) (hP : IsProjectiveDiagramModel Pair SSet.{0} P)
    (hI : IsInjectiveDiagramModel Pair SSet.{0} I),
      (BifibrantFor I point ∧ ¬ BifibrantFor P point) ∧
        ∃ f : nerve (FullSubcategory (BifibrantFor P)) ⟶ nerve (FullSubcategory (BifibrantFor I)),
          categoricalEquivalences f ∧ ∀ {S : SSet.{0}} (s : S ⟶ nerve Pair),
            AreHomotopic
              (evaluationMap (hP.bifibrantFor_obj spaces_isSimplicial kan_isCombinatorial) s)
              (f ≫ evaluationMap
                (hI.bifibrantFor_obj spaces_isSimplicial kan_isCombinatorial) s) := by
  obtain ⟨P, I, hP, hI⟩ := exists_projective_injective_diagramModels Pair spaces_isSimplicial
    kan_isCombinatorial.{0}
  obtain ⟨f, hf, h'⟩ := exists_nerve_equivalence_projective_injective spaces_isSimplicial
    kan_isCombinatorial.{0} hP hI
  refine ⟨P, I, hP, hI, ⟨⟨?_, ?_⟩, fun h ↦ ?_⟩, f, hf, h'⟩
  · let := I
    exact (isCofibrant_iff_of_isInitial fromEmpty emptyIsInitial).2
      ((cofibration_iff _).2 (hI.cofibrations_eq ▸ fromEmpty_mem))
  · let := I
    exact (isFibrant_iff_of_isTerminal (𝟙 point) pointIsTerminal).2 inferInstance
  · let := P
    have hc : projectiveCofibrations fromEmpty := hP.cofibrations_eq ▸ (cofibration_iff _).1
      ((isCofibrant_iff_of_isInitial fromEmpty emptyIsInitial).1 h.1)
    have := hc _ toPoint_mem
    have sq : CommSq (emptyIsInitial.to _) fromEmpty toPoint (𝟙 point) :=
      ⟨emptyIsInitial.hom_ext _ _⟩
    exact no_section sq.lift

/-- The weakly contractible diagrams form a full subcategory which contains both kinds of
replacements. So the comparison maps agree for the full subcategory of the simplicial sets `X` with
`X ⟶ Δ⁰` a weak equivalence. The diagram `Δ⁰ ⇉ Δ⁰` lies in it. -/
example {P I : ModelCategory Diagrams} (hP : IsProjectiveDiagramModel Pair SSet.{0} P)
    (hI : IsInjectiveDiagramModel Pair SSet.{0} I) {S : SSet.{0}} (s : S ⟶ nerve Pair) :
    (∀ c, IsWeaklyContractible (point.toEnrichedFunctor.obj c)) ∧
      (categoricalEquivalences (chunkEvaluationMap
          (hP.bifibrantFor_obj spaces_isSimplicial kan_isCombinatorial)
            IsWeaklyContractible s) ↔
        categoricalEquivalences (chunkEvaluationMap
          (hI.bifibrantFor_obj spaces_isSimplicial kan_isCombinatorial)
            IsWeaklyContractible s)) := by
  have key {X Y : SSet.{0}} (t : X ⟶ Y) (ht : weakEquivalences SSet.{0} t) :
      IsWeaklyContractible X ↔ IsWeaklyContractible Y := by
    have h : t ≫ stdSimplex.isTerminalObj₀.from Y = stdSimplex.isTerminalObj₀.from X :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    change weakEquivalences SSet.{0} _ ↔ weakEquivalences SSet.{0} _
    rw [← h]
    exact (weakEquivalences SSet.{0}).precomp_iff _ _ ht
  refine ⟨fun c ↦ ?_, categoricalEquivalences_chunkEvaluationMap_projective_iff_injective
    spaces_isSimplicial kan_isCombinatorial hP hI
    (hasCofibrantReplacementsIn_of_weakEquivalence P fun F G t ht hG c ↦
      (key _ ((hP.weakEquivalences_eq ▸ ht :) c)).2 (hG c))
    (hasFibrantReplacementsIn_of_weakEquivalence I fun F G t ht hF c ↦
      (key _ ((hI.weakEquivalences_eq ▸ ht :) c)).1 (hF c)) s⟩
  have h : stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{0}) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  change weakEquivalences SSet.{0} (stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{0}))
  exact h ▸ (weakEquivalence_iff _).1 inferInstance

end

end HigherToposTheoryExamples
