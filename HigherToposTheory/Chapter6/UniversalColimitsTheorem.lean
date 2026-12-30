module

public import HigherToposTheory.Chapter6.LiteralAccessibility
public import HigherToposTheory.Chapter6.UniversalColimitsPrL
import HigherToposTheory.Chapter5.PresentableJoyalPullbacks
import HigherToposTheory.Chapter5.PresentableProducts
import HigherToposTheory.Chapter5.SubcategoryLimitClosureComplete
import HigherToposTheory.Chapter6.PresentableFullSubcategories

/-!
# Unconditional HTT Theorem 6.1.3.9 with `(3)` valued in `Pr^L`

[HTT Theorem 6.1.3.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=566) (April 9, 2017,
printed p. 548) characterizes colimit universality and arrow-category descent on a presentable
∞-category `X` via four mutually equivalent properties, where clause `(3)` asks for a
small-limit-preserving classifying map `Xᵒᵖ ⟶ Pr^L` of target evaluation `Fun(Δ¹, X) ⟶ X`
(represented in dual form by a small-colimit-preserving map `X ⟶ (Pr^L)ᵒᵖ`).

In `Chapter6.UniversalColimitsPrL`, the printed four-way equivalence was reduced to two small-limit
properties of `prL.{u} ⊆ largeCatInfinity.{u}`: existence of `u`-small limits in `prL.{u}` and
their preservation by `prL.{u}.ι`. Here we establish both small-limit properties of `prL.{u}` from
small products of presentable quasicategories (`Chapter5.PresentableProducts`), Joyal homotopy
pullbacks of presentable quasicategories (`Chapter5.PresentableJoyalPullbacks`), and general
replete-subcategory limit closure (`Chapter5.SubcategoryLimitClosureComplete`), thereby proving
HTT Theorem 6.1.3.9 unconditionally under both `IsPresentableQuasicategory` and the literal
`Ind_κ`-presentation definition `IsIndAccessible ∧ AdmitsSmallColimits`.

## Main declarations

* `SmallColimitDescent.prL_admitsSmallLimitsOfSize`,
  `SmallColimitDescent.prL_ι_preservesSmallLimitsOfSize`: `prL.{u}` admits `u`-small limits and
  `prL.{u}.ι : prL.{u} ⟶ largeCatInfinity.{u}` preserves them.
* `SmallColimitDescent.isLimitDiagram_prL_iff_comp_ι`,
  `SmallColimitDescent.isColimitDiagram_largePrLOp_iff_comp_ι`,
  `SmallColimitDescent.preservesSmallColimits_largePrLOp_iff_comp_ι`: unconditional creation and
  reflection of `u`-small limits in `prL.{u}` and `u`-small colimits in `largePrLOp.{u}`.
* `SmallColimitDescent.universalColimits_tfae_prL`: unconditional HTT Theorem 6.1.3.9 for
  `IsPresentableQuasicategory.{u, u + 1} X`.
* `SmallColimitDescent.universalColimits_tfae_prL_of_isIndAccessible`: unconditional HTT Theorem
  6.1.3.9 under literal `Ind_κ`-accessibility (`IsIndAccessible.{u} X`) and `u`-small colimits.
* `SmallColimitDescent.exists_largePrLOp_classifier_of_isInfinityTopos`,
  `SmallColimitDescent.universalColimits_conditions_of_isInfinityTopos`: every ∞-topos
  `IsInfinityTopos.{u, u + 1} X` unconditionally satisfies all four clauses `(1)`–`(4)`.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open HigherToposTheory.ColimitPreservingSubcategoryCriteria
open HigherToposTheory.SubcategoryLimitClosureComplete
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory.SmallColimitDescent

noncomputable section

/-! ### Small limits in `prL.{u}` and preservation by `prL.{u}.ι` -/

private def prLSubcatSpec : CatInfinitySubcategory.{u + 1} where
  obj X := IsPresentableQuasicategory.{u, u + 1} X
  hom F := PresheafAmbient.PreservesSmallColimits.{u, u + 1} F
  obj_of_categoricalEquivalence he hC :=
    (isPresentableQuasicategory_iff_of_categoricalEquivalences he).1 hC
  hom_id C _ _ := preservesSmallColimits_id C
  hom_comp _ _ _ hf hg := preservesSmallColimits_comp hf hg
  hom_of_areHomotopic _ _ h hf := (preservesSmallColimits_iff_of_areHomotopic h).1 hf
  hom_of_categoricalEquivalence _ _ he := preservesSmallColimits_of_categoricalEquivalences he

private theorem mem_prL_one_iff_prLSubcatSpec (x : largeCatInfinity.{u} _⦋1⦌) :
    x ∈ prL.{u}.obj (op ⦋1⦌) ↔ x ∈ prLSubcatSpec.{u}.subcomplex.obj (op ⦋1⦌) := by
  let e : (largeCatInfinity.{u}).Edge ((largeCatInfinity.{u}).δ 1 x)
      ((largeCatInfinity.{u}).δ 0 x) := Edge.mk' x
  have hEdge : SSet.yonedaEquiv
      ((catInfinity.edgeEquiv (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ 1 x))
        (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ 0 x))).symm (edgeFunctor e)).val = x := by
    unfold edgeFunctor
    rw [Equiv.symm_apply_apply]
    exact Equiv.apply_symm_apply SSet.yonedaEquiv x
  have hL : x ∈ prL.{u}.obj (op ⦋1⦌) ↔
      IsPresentableQuasicategory.{u, u + 1}
        (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ 1 x)).1 ∧
      IsPresentableQuasicategory.{u, u + 1}
        (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ 0 x)).1 ∧
      PresheafAmbient.PreservesSmallColimits.{u, u + 1} (edgeFunctor e) := by
    conv_lhs => rw [← hEdge]
    exact mem_prL_edgeEquiv_symm_iff (edgeFunctor e)
  exact hL.trans (prLSubcatSpec.{u}.mem_subcomplex_edge_iff e).symm

private theorem yonedaEquiv_symm_map_catInfinity {n : SimplexCategoryᵒᵖ}
    (σ : largeCatInfinity.{u}.obj n) {k : SimplexCategory} (θ : k ⟶ n.unop) :
    SSet.yonedaEquiv.symm ((largeCatInfinity.{u}).map θ.op σ) =
      stdSimplex.map θ ≫ SSet.yonedaEquiv.symm σ := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]

private theorem prL_eq_prLSubcatSpec_subcomplex :
    prL.{u} = prLSubcatSpec.{u}.subcomplex := by
  apply le_antisymm
  · intro n σ hσ
    cases n with | op m =>
    exact (prLSubcatSpec.{u}.mem_subcomplex_iff_edges σ).2 fun θ ↦
      (mem_prL_one_iff_prLSubcatSpec _).1 (prL.{u}.map θ.op hσ)
  · intro n σ hσ
    have hMap (k : SimplexCategory) (θ : ⦋1⦌ ⟶ n.unop) (β : k ⟶ ⦋1⦌) :
        stdSimplex.map β ≫ SSet.yonedaEquiv.symm ((largeCatInfinity.{u}).map θ.op σ) =
          stdSimplex.map (β ≫ θ) ≫ SSet.yonedaEquiv.symm σ := by
      rw [yonedaEquiv_symm_map_catInfinity, ← Category.assoc, ← stdSimplex.map_comp]
    refine ⟨fun i ↦ ?_, fun θ ↦ ?_⟩
    · let θ : ⦋1⦌ ⟶ n.unop := SimplexCategory.σ 0 ≫ i
      have h1 : (largeCatInfinity.{u}).map θ.op σ ∈ prL.{u}.obj (op ⦋1⦌) :=
        (mem_prL_one_iff_prLSubcatSpec _).2 (prLSubcatSpec.{u}.subcomplex.map θ.op hσ)
      have h := h1.1 (SimplexCategory.δ 1)
      rw [hMap] at h
      have hθ : SimplexCategory.δ 1 ≫ θ = i := by
        dsimp only [θ]
        rw [← Category.assoc,
          show SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 _ from
            SimplexCategory.δ_comp_σ_succ (i := 0),
          Category.id_comp]
      rwa [hθ] at h
    · intro K _ q hq
      have h1 : (largeCatInfinity.{u}).map θ.op σ ∈ prL.{u}.obj (op ⦋1⦌) :=
        (mem_prL_one_iff_prLSubcatSpec _).2 (prLSubcatSpec.{u}.subcomplex.map θ.op hσ)
      have h : PresheafAmbient.PreservesSmallColimits.{u, u + 1}
          (catInfinityEdgeFunctor (stdSimplex.map (𝟙 ⦋1⦌) ≫
            SSet.yonedaEquiv.symm ((largeCatInfinity.{u}).map θ.op σ))) :=
        fun {K'} _ q' hq' ↦ h1.2 (𝟙 ⦋1⦌) q' hq'
      rw [hMap, Category.id_comp] at h
      exact h q hq

private theorem satisfiesSmallProductLimitCriterion_prLSubcatSpec :
    SatisfiesSmallProductLimitCriterion.{u} prLSubcatSpec.{u} := by
  intro I _ X hQ hX
  let : ∀ i, (X i).Quasicategory := hQ
  refine ⟨isPresentableQuasicategory_pi_of_small hX,
    fun i {K} _ c hc ↦ (isColimitDiagram_pi_iff c).1 hc i,
    fun Z _ _ F ↦ ⟨fun hF i {K} _ c hc ↦ ?_, fun hF {K} _ c hc ↦ ?_⟩⟩
  · exact (congrArg (IsColimitDiagram (K := K)) (Category.assoc c F (Pi.π X i))).mp
      ((isColimitDiagram_pi_iff (c ≫ F)).1 (hF c hc) i)
  · refine (isColimitDiagram_pi_iff (c ≫ F)).2 fun i ↦ ?_
    exact (congrArg (IsColimitDiagram (K := K)) (Category.assoc c F (Pi.π X i))).mpr
      (hF i c hc)

private theorem satisfiesHomotopyPullbackLimitCriterion_prLSubcatSpec :
    prLSubcatSpec.{u}.SatisfiesHomotopyPullbackLimitCriterion := by
  intro P X B Y _ _ _ _ a b p q sq hX hB hY hp hq
  obtain ⟨hP, hDet, hb, ha⟩ := sq.presentable.{u, u + 1} hX hB hY hp hq
  exact ⟨hP, ha, hb, fun Z _ hZ F ↦ (hDet Z hZ F).trans And.comm⟩

/-- `prL.{u}` admits all `u`-small limits. -/
theorem prL_admitsSmallLimitsOfSize :
    AdmitsSmallLimitsOfSize.{u, u + 2} (prL.{u} : SSet.{u + 2}) := by
  rw [prL_eq_prLSubcatSpec_subcomplex.{u}]
  exact admitsSmallLimitsOfSize_subcomplex prLSubcatSpec.{u}
    satisfiesSmallProductLimitCriterion_prLSubcatSpec.{u}
    satisfiesHomotopyPullbackLimitCriterion_prLSubcatSpec.{u}

/-- The inclusion `prL.{u}.ι : prL.{u} ⟶ largeCatInfinity.{u}` preserves all `u`-small limits. -/
theorem prL_ι_preservesSmallLimitsOfSize :
    PreservesSmallLimitsOfSize.{u, u + 2} prL.{u}.ι := by
  intro K _ q hq
  have h : ∀ (S : (largeCatInfinity.{u}).Subcomplex),
      S = prLSubcatSpec.{u}.subcomplex →
      ∀ r : simplicialLeftCone K ⟶ S, IsLimitDiagram r → IsLimitDiagram (r ≫ S.ι) := by
    rintro _ rfl r hr
    exact preservesSmallLimitsOfSize_subcomplex_ι prLSubcatSpec.{u}
      satisfiesSmallProductLimitCriterion_prLSubcatSpec.{u}
      satisfiesHomotopyPullbackLimitCriterion_prLSubcatSpec.{u} r hr
  exact h prL.{u} prL_eq_prLSubcatSpec_subcomplex.{u} q hq

/-- Unconditional limit detection and preservation in `prL.{u}`: a `u`-small left cone in
`prL.{u}` is a limit cone if and only if its composite with `prL.{u}.ι` is a limit cone in
`largeCatInfinity.{u}`. -/
theorem isLimitDiagram_prL_iff_comp_ι {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K]
    (q : simplicialLeftCone K ⟶ prL.{u}) :
    IsLimitDiagram q ↔ IsLimitDiagram (q ≫ prL.{u}.ι) :=
  isLimitDiagram_prL_iff prL_admitsSmallLimitsOfSize.{u} prL_ι_preservesSmallLimitsOfSize.{u} q

/-- Unconditional colimit detection and preservation in `largePrLOp.{u}`: a `u`-small right cone in
`largePrLOp.{u}` is a colimit cocone if and only if its composite with `largePrLOp.{u}.ι` is a
colimit cocone in `ambientOppositeCatInfinity.{u + 1}`. -/
theorem isColimitDiagram_largePrLOp_iff_comp_ι {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K]
    (q : simplicialJoin K (Δ[0] : SSet.{u + 2}) ⟶ largePrLOp.{u}) :
    IsColimitDiagram q ↔ IsColimitDiagram (q ≫ largePrLOp.{u}.ι) :=
  isColimitDiagram_largePrLOp_iff prL_admitsSmallLimitsOfSize.{u}
    prL_ι_preservesSmallLimitsOfSize.{u} q

/-- A functor into `largePrLOp.{u}` preserves `u`-small colimits if and only if its composite with
`largePrLOp.{u}.ι : largePrLOp.{u} ⟶ ambientOppositeCatInfinity.{u + 1}` preserves `u`-small
colimits. -/
theorem preservesSmallColimits_largePrLOp_iff_comp_ι {T : SSet.{u + 2}}
    (χ : T ⟶ largePrLOp.{u}) :
    PresheafAmbient.PreservesSmallColimits.{u, u + 2} χ ↔
      PresheafAmbient.PreservesSmallColimits.{u, u + 2} (χ ≫ largePrLOp.{u}.ι) :=
  preservesSmallColimits_largePrLOp_iff prL_admitsSmallLimitsOfSize.{u}
    prL_ι_preservesSmallLimitsOfSize.{u} χ

/-! ### Unconditional HTT Theorem 6.1.3.9 -/

/-- **HTT Theorem 6.1.3.9.** For a presentable ∞-category `X` (`IsPresentableQuasicategory.{u, u + 1} X`),
the four printed clauses are unconditionally equivalent:
1. `X` has `u`-small universal colimits (`HasSmallUniversalColimits.{u + 1, u} X`) together with
   pushout stability of Cartesian arrows in `Fun(Δ¹, X)` (`HasCartesianArrowPushouts X`);
2. `X` has `u`-small universal colimits together with locality of `Set.univ`
   (`LocalMorphismClasses.IsLocalMorphismClass`);
3. target evaluation `Fun(Δ¹, X) ⟶ X` admits a `u`-small-colimit-preserving classifying map into
   `largePrLOp.{u}` (dual to a `u`-small-limit-preserving map `Xᵒᵖ ⟶ prL.{u}`);
4. small-colimit descent holds in `X` across every `u`-small diagram shape `K`. -/
theorem universalColimits_tfae_prL {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsPresentableQuasicategory.{u, u + 1} X) :
    List.TFAE
      [HasSmallUniversalColimits.{u + 1, u} X ∧ HasCartesianArrowPushouts X,
        HasSmallUniversalColimits.{u + 1, u} X ∧
          LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u}
            (Set.univ : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)),
        ∃ χ : (SSet.uliftFunctor.{u + 2, u + 1}).obj X ⟶ largePrLOp.{u},
          ClassifiesCartesianFibration (arrowEndpoint X 1) (χ ≫ largePrLOp.{u}.ι) ∧
            PresheafAmbient.PreservesSmallColimits.{u, u + 2} χ,
        ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K]
          (α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X),
          IsColimitDiagram (α ≫ arrowEndpoint X 1) →
          IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ α) →
          (IsColimitDiagram (α ≫ arrowEndpoint X 0) ↔ IsCartesianTransformation α)] :=
  universalColimits_tfae_of_prLLimits hX prL_admitsSmallLimitsOfSize.{u}
    prL_ι_preservesSmallLimitsOfSize.{u}

/-- **HTT Theorem 6.1.3.9** with presentability phrased literally via HTT Definitions 5.4.2.1 and
5.5.0.1: `X` is `Ind_κ`-accessible (`IsIndAccessible.{u} X`) and admits all `u`-small colimits
(`PresheafAmbient.AdmitsSmallColimits.{u, u + 1} X`). -/
theorem universalColimits_tfae_prL_of_isIndAccessible {X : SSet.{u + 1}} [X.Quasicategory]
    (hAcc : IsIndAccessible.{u} X)
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} X) :
    List.TFAE
      [HasSmallUniversalColimits.{u + 1, u} X ∧ HasCartesianArrowPushouts X,
        HasSmallUniversalColimits.{u + 1, u} X ∧
          LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u}
            (Set.univ : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)),
        ∃ χ : (SSet.uliftFunctor.{u + 2, u + 1}).obj X ⟶ largePrLOp.{u},
          ClassifiesCartesianFibration (arrowEndpoint X 1) (χ ≫ largePrLOp.{u}.ι) ∧
            PresheafAmbient.PreservesSmallColimits.{u, u + 2} χ,
        ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K]
          (α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X),
          IsColimitDiagram (α ≫ arrowEndpoint X 1) →
          IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ α) →
          (IsColimitDiagram (α ≫ arrowEndpoint X 0) ↔ IsCartesianTransformation α)] :=
  universalColimits_tfae_prL (isPresentableQuasicategory_iff_isIndAccessible.2 ⟨hAcc, hColim⟩)

/-- For any ∞-topos `X` (`IsInfinityTopos.{u, u + 1} X`), target evaluation
`arrowEndpoint X 1 : Fun(Δ¹, X) ⟶ X` is unconditionally classified by a `u`-small-colimit-preserving
functor into `largePrLOp.{u}` (equivalently, a `u`-small-limit-preserving functor `Xᵒᵖ ⟶ prL.{u}`). -/
theorem exists_largePrLOp_classifier_of_isInfinityTopos {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    ∃ χ : (SSet.uliftFunctor.{u + 2, u + 1}).obj X ⟶ largePrLOp.{u},
      ClassifiesCartesianFibration (arrowEndpoint X 1) (χ ≫ largePrLOp.{u}.ι) ∧
        PresheafAmbient.PreservesSmallColimits.{u, u + 2} χ := by
  have hPres := hX.isPresentableQuasicategory
  let : X.Quasicategory := hPres.1.2.choose_spec.1.quasicategory
  exact ((universalColimits_tfae_prL hPres).out 1 3).1
    hX.universalColimits_and_cartesianArrowPushouts

/-- Every ∞-topos `X` (`IsInfinityTopos.{u, u + 1} X`) unconditionally satisfies all four
equivalent conditions `(1)`–`(4)` of HTT Theorem 6.1.3.9. -/
theorem universalColimits_conditions_of_isInfinityTopos {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    (HasSmallUniversalColimits.{u + 1, u} X ∧ HasCartesianArrowPushouts X) ∧
      (HasSmallUniversalColimits.{u + 1, u} X ∧
        LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u}
          (Set.univ : Set ((Δ[1] : SSet.{u + 1}) ⟶ X))) ∧
      (∃ χ : (SSet.uliftFunctor.{u + 2, u + 1}).obj X ⟶ largePrLOp.{u},
        ClassifiesCartesianFibration (arrowEndpoint X 1) (χ ≫ largePrLOp.{u}.ι) ∧
          PresheafAmbient.PreservesSmallColimits.{u, u + 2} χ) ∧
      (∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K]
        (α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X),
        IsColimitDiagram (α ≫ arrowEndpoint X 1) →
        IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ α) →
        (IsColimitDiagram (α ≫ arrowEndpoint X 0) ↔ IsCartesianTransformation α)) := by
  have hPres := hX.isPresentableQuasicategory
  let : X.Quasicategory := hPres.1.2.choose_spec.1.quasicategory
  have hTfae := universalColimits_tfae_prL hPres
  have h1 := hX.universalColimits_and_cartesianArrowPushouts
  exact ⟨h1, (hTfae.out 1 2).1 h1, (hTfae.out 1 3).1 h1, (hTfae.out 1 4).1 h1⟩

end

end HigherToposTheory.SmallColimitDescent
