module

import HigherToposTheory.Chapter3.EnrichedModel.AmbientChunk
import HigherToposTheory.Chapter3.EnrichedModel.KanExcellentModelCategory
import HigherToposTheory.Chapter1.KanModelStructure

/-!
# The enriched action of the chunk factorizations of simplicial sets on a moving simplex

[HTT Example A.3.4.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=903), April 9, 2017,
printed p. 885, for `S = A = sSet` with the Kan–Quillen model structure, enriched over itself by
its internal hom. The factorizations of Definition A.3.4.1 produced by the enriched small object
argument (`EnrichedSmallObject.chunkFactorizations`, through `EnrichedModel.fanFactorization` and
`EnrichedModel.cofanFactorization`) have middle terms that are `sSet`-enriched functors on
finite families. Here their action on mapping objects is evaluated on a nondegenerate
1-simplex `σ` of the mapping space between two distinct families: the constant families at
`Δ[0]` and at `Δ[1]`, with every component of `σ` the 1-simplex `Δ[1] → Map(Δ[0], Δ[1])`
given by the identity of `Δ[1]`.

For the factorization of the fan with one branch, and of the cofan with one branch, the image
of `σ` under the enriched action of the middle functor is a nondegenerate 1-simplex of the
mapping space between the two middle objects, and its composites with each leg are the
composites of the components of `σ` with that leg (the naturality square of the leg, on the
moving simplex `σ`). The inputs of `chunkFactorizations` exist for `sSet`.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet Opposite
open MonoidalClosed (curry uncurry pre uncurry_curry uncurry_natural_left
  enrichedOrdinaryCategorySelf_eHomWhiskerLeft enrichedOrdinaryCategorySelf_eHomWhiskerRight)
open scoped Simplicial HigherToposTheory.EnrichedChunk
open HigherToposTheory HigherToposTheory.EnrichedModel HigherToposTheory.EnrichedChunk
open HigherToposTheory.EnrichedSmallObject
open Enriched.FunctorCategory (enrichedHomπ)

namespace HigherToposTheory.Examples.ChunkFactorizationNaturality

noncomputable section

attribute [local instance] kanQuillenModelCategory

local instance : IsMonoidalModelCategory SSet.{0} := kanQuillen_isMonoidalModelCategory.{0}

local instance (X : SSet.{0}) : PreservesColimit (Functor.empty.{0} SSet.{0}) (tensorLeft X) :=
  have := isExcellentModelCategory_kan.{0}.preservesColimits_tensorLeft X
  have := preservesColimitsOfSize_shrink.{0, 0, 0, 0} (tensorLeft X)
  inferInstance

local instance (X : SSet.{0}) : PreservesColimit (Functor.empty.{0} SSet.{0}) (tensorRight X) :=
  have := isExcellentModelCategory_kan.{0}.preservesColimits_tensorRight X
  have := preservesColimitsOfSize_shrink.{0, 0, 0, 0} (tensorRight X)
  inferInstance

local instance : IsLocallyPresentable.{0} SSet.{0} :=
  isExcellentModelCategory_kan.{0}.isLocallyPresentable

-- `sSet` is enriched over itself by its internal hom here, not by Mathlib's simplicial
-- structure `[n] ↦ Hom(X ⊗ Δ[n], Y)`.
attribute [-instance] SimplicialObject.instSimplicialCategorySSet
  SimplicialObject.instSimplicialCategory SimplicialObject.instEnrichedCategorySSet
  Enriched.Functor.instEnrichedCategoryFunctorType
attribute [local instance] MonoidalClosed.enrichedOrdinaryCategorySelf

/-! ### Legs on the internal hom -/

/-- The enriched naturality square of a leg, with the self-enrichment of `sSet` written out:
postcomposition is `ihom.map` and precomposition is `pre`. -/
theorem leg_naturality {J : Type} [SmallCategory J] {P : ObjectProperty SSet.{0}}
    {F G : EnrichedFunctor SSet.{0} (Families P J) SSet.{0}} (α : Leg SSet.{0} F G)
    (D E : Families P J) :
    F.map D E ≫ (ihom (F.obj D)).map (α.component SSet.{0} E) =
      G.map D E ≫ (pre (α.component SSet.{0} D)).app (G.obj E) := by
  have h := EnrichedFunctorCategory.component_naturality
    (F := EnrichedFunctorCategory.of F) (G := EnrichedFunctorCategory.of G) α D E
  rw [enrichedOrdinaryCategorySelf_eHomWhiskerLeft,
    enrichedOrdinaryCategorySelf_eHomWhiskerRight] at h
  rw [leg_component_eq, leg_component_eq]
  exact h

/-! ### The moving simplex -/

/-- The constant family at a simplicial set. -/
abbrev constFamily (J : Type) [SmallCategory J] (X : SSet.{0}) :
    Families (⊤ : ObjectProperty SSet.{0}) J :=
  ⟨(Functor.const J).obj X, fun _ ↦ trivial⟩

/-- The 1-simplex of `Map(Δ[0], Δ[1])` given by the identity of `Δ[1]`. -/
def s : (Δ[1] : SSet.{0}) ⟶ (ihom Δ[0]).obj Δ[1] :=
  curry (CartesianMonoidalCategory.snd _ _)

/-- Evaluation at the vertex of `Δ[0]`, a retraction of `s`. -/
def evalVertex : (ihom (Δ[0] : SSet.{0})).obj Δ[1] ⟶ Δ[1] :=
  CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ uncurry (𝟙 _)

theorem s_evalVertex : s ≫ evalVertex = 𝟙 _ := by
  unfold evalVertex
  rw [CartesianMonoidalCategory.comp_lift_assoc, Category.comp_id,
    show s ≫ stdSimplex.isTerminalObj₀.from _ = stdSimplex.isTerminalObj₀.from _ from
      stdSimplex.isTerminalObj₀.hom_ext _ _,
    show CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from Δ[1]) s =
        CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 _) ≫ (_ ◁ s) by
      rw [CartesianMonoidalCategory.lift_whiskerLeft, Category.id_comp],
    Category.assoc, ← uncurry_natural_left, Category.comp_id, s, uncurry_curry,
    CartesianMonoidalCategory.lift_snd]

/-- The 1-simplex of the mapping space from the constant family at `Δ[0]` to the constant family
at `Δ[1]` all of whose components are `s`. -/
def σMap (J : Type) [SmallCategory J] :
    (Δ[1] : SSet.{0}) ⟶ (constFamily J Δ[0] ⟶[SSet.{0}] constFamily J Δ[1]) :=
  end_.lift (fun _ ↦ s) (fun _ _ _ ↦ by
    simp
    rfl)

/-- The moving simplex, as a 1-simplex of the mapping space. -/
def σ (J : Type) [SmallCategory J] :
    (constFamily J Δ[0] ⟶[SSet.{0}] constFamily J Δ[1]) _⦋1⦌ :=
  SSet.yonedaEquiv (σMap J)

theorem σMap_π (J : Type) [SmallCategory J] (j : J) :
    σMap J ≫ enrichedHomπ SSet.{0} (constFamily J Δ[0]).obj (constFamily J Δ[1]).obj j = s :=
  end_.lift_π _ _ j

/-- A 1-simplex with a retraction is nondegenerate. -/
theorem nonDegenerate_of_retraction {X : SSet.{0}} (f : Δ[1] ⟶ X) (r : X ⟶ Δ[1])
    (h : f ≫ r = 𝟙 _) : SSet.yonedaEquiv f ∈ X.nonDegenerate 1 := by
  apply nonDegenerate_of_app_apply r
  rw [← SSet.yonedaEquiv_comp, h]
  exact (stdSimplex.objEquiv_symm_mem_nonDegenerate_iff_mono (𝟙 _)).2 inferInstance

/-- The two families are distinct: `Δ[0]` has one vertex and `Δ[1]` has two. -/
theorem constFamily_ne (J : Type) [SmallCategory J] (j : J) :
    constFamily J Δ[0] ≠ constFamily J Δ[1] := by
  intro h
  have h₀ : ((Δ[0] : SSet.{0}) _⦋0⦌) = (Δ[1] : SSet.{0}) _⦋0⦌ :=
    congrArg (fun D : Families (⊤ : ObjectProperty SSet.{0}) J ↦ D.obj.obj j _⦋0⦌) h
  have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  have : Subsingleton ((Δ[0] : SSet.{0}) _⦋0⦌) := stdSimplex.obj₀Equiv.subsingleton
  rw [h₀] at this
  have h01 := stdSimplex.obj₀Equiv.symm.injective
    (Subsingleton.elim (stdSimplex.obj₀Equiv.{0} (n := 1).symm 0) (stdSimplex.obj₀Equiv.symm 1))
  exact absurd h01 (by decide)

/-- The simplex `σ` is nondegenerate: its component at any object is `s`, which has the
retraction `evalVertex`. -/
theorem σ_nonDegenerate (J : Type) [SmallCategory J] (j : J) :
    σ J ∈ (constFamily J Δ[0] ⟶[SSet.{0}] constFamily J Δ[1]).nonDegenerate 1 :=
  nonDegenerate_of_retraction _
    (enrichedHomπ SSet.{0} (constFamily J Δ[0]).obj (constFamily J Δ[1]).obj j ≫ evalVertex)
    (by rw [← Category.assoc, σMap_π, s_evalVertex])

/-- The enriched action of a functor on finite families with a leg out of the evaluation at
`j`, followed by a leg into the evaluation at `k` whose composite at the constant family at
`Δ[1]` is the identity, sends `σ` to a nondegenerate 1-simplex. -/
theorem map_σ_nonDegenerate {J : Type} [SmallCategory J] {j k : J}
    (M : EnrichedFunctor SSet.{0} (Families (⊤ : ObjectProperty SSet.{0}) J) SSet.{0})
    (α : Leg SSet.{0} (EnrichedChunk.evaluation SSet.{0} ⊤ j) M)
    (β : Leg SSet.{0} M (EnrichedChunk.evaluation SSet.{0} ⊤ k))
    (hαβ : α.component SSet.{0} (constFamily J Δ[1]) ≫ β.component SSet.{0} (constFamily J Δ[1]) =
      𝟙 _) :
    (M.map (constFamily J Δ[0]) (constFamily J Δ[1])).app _ (σ J) ∈
      ((ihom (M.obj (constFamily J Δ[0]))).obj (M.obj (constFamily J Δ[1]))).nonDegenerate 1 := by
  rw [σ, ← SSet.yonedaEquiv_comp]
  let D₀ := constFamily J Δ[0]
  let D₁ := constFamily J Δ[1]
  have hπ : σMap J ≫ (EnrichedChunk.evaluation SSet.{0} ⊤ j).map D₀ D₁ = s := σMap_π J j
  have key : σMap J ≫ M.map D₀ D₁ ≫ (pre (α.component SSet.{0} D₀)).app _ ≫
      (ihom ((EnrichedChunk.evaluation SSet.{0} ⊤ j).obj D₀)).map (β.component SSet.{0} D₁) =
        s := by
    rw [← reassoc_of% leg_naturality α D₀ D₁, ← Functor.map_comp, hαβ]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact hπ
  refine nonDegenerate_of_retraction _ ((pre (α.component SSet.{0} D₀)).app _ ≫
    (ihom ((EnrichedChunk.evaluation SSet.{0} ⊤ j).obj D₀)).map (β.component SSet.{0} D₁) ≫
      evalVertex) ?_
  rw [Category.assoc]
  erw [reassoc_of% key]
  exact s_evalVertex

/-! ### The factorizations produced by the enriched small object argument -/

/-- **The fan factorization of Example A.3.4.4 on a moving simplex.** Let `M` be the middle
functor of the factorization of the fans with one branch, `D(∗) → D(0)`, produced by the enriched
small object argument for `sSet`, from any small generating sets `I`, `K`. The constant families
`D₀ = Δ[0]` and `D₁ = Δ[1]` are distinct, `σ` is a nondegenerate 1-simplex of `Map(D₀, D₁)`, and
`M(σ)` is a nondegenerate 1-simplex of `Map(M D₀, M D₁)`. Its composites with the left leg
`ℓ : D(∗) → M D` and with the right leg `r : M D → D(0)` are the components of `σ` at `∗` and
at `0` composed with the legs: `M(σ) ∘ ℓ_{D₀} = ℓ_{D₁} ∘ σ_∗` and `r_{D₁} ∘ M(σ) = σ_0 ∘ r_{D₀}`. -/
example (T : EnrichedTensors SSet.{0} SSet.{0}) (R : EnrichedCotensors SSet.{0} SSet.{0})
    (hT : T.IsModelCompatible) (I K : MorphismProperty SSet.{0}) [MorphismProperty.IsSmall.{0} I]
    [MorphismProperty.IsSmall.{0} K] (hI : I.rlp = trivialFibrations SSet.{0})
    (hK : K.rlp = fibrations SSet.{0}) :
    let F := fanFactorization T (chunkFactorizations T R hT
      isExcellentModelCategory_kan.allCofibrant I K hI hK).product 1
    let D₀ := constFamily (FanShape 1) Δ[0]
    let D₁ := constFamily (FanShape 1) Δ[1]
    let ℓ := F.left
    let r := F.right 0
    D₀ ≠ D₁ ∧ σ (FanShape 1) ∈ (D₀ ⟶[SSet.{0}] D₁).nonDegenerate 1 ∧
      (F.middle.map D₀ D₁).app _ (σ (FanShape 1)) ∈
        ((ihom (F.middle.obj D₀)).obj (F.middle.obj D₁)).nonDegenerate 1 ∧
      ((pre (ℓ.component SSet.{0} D₀)).app _).app _ ((F.middle.map D₀ D₁).app _ (σ (FanShape 1))) =
        ((ihom Δ[0]).map (ℓ.component SSet.{0} D₁)).app _
          ((enrichedHomπ SSet.{0} D₀.obj D₁.obj WithInitial.star).app _ (σ (FanShape 1))) ∧
      ((ihom (F.middle.obj D₀)).map (r.component SSet.{0} D₁)).app _
          ((F.middle.map D₀ D₁).app _ (σ (FanShape 1))) =
        ((pre (r.component SSet.{0} D₀)).app _).app _
          ((enrichedHomπ SSet.{0} D₀.obj D₁.obj (WithInitial.of ⟨0⟩)).app _ (σ (FanShape 1))) := by
  intro F D₀ D₁ ℓ r
  refine ⟨constFamily_ne _ WithInitial.star, σ_nonDegenerate _ WithInitial.star,
    map_σ_nonDegenerate F.middle ℓ r ((F.factors D₁ 0).trans rfl), ?_, ?_⟩
  · simp only [σ, ← SSet.yonedaEquiv_comp]
    exact congrArg (fun f ↦ SSet.yonedaEquiv (σMap _ ≫ f)) (leg_naturality ℓ D₀ D₁).symm
  · simp only [σ, ← SSet.yonedaEquiv_comp]
    exact congrArg (fun f ↦ SSet.yonedaEquiv (σMap _ ≫ f)) (leg_naturality r D₀ D₁)

/-- **The cofan factorization of Example A.3.4.4 on a moving simplex**, for the cofans with one
branch `D(0) → D(∗)`, from any small generating sets `I`, `K`. -/
example (T : EnrichedTensors SSet.{0} SSet.{0}) (R : EnrichedCotensors SSet.{0} SSet.{0})
    (hT : T.IsModelCompatible) (I K : MorphismProperty SSet.{0}) [MorphismProperty.IsSmall.{0} I]
    [MorphismProperty.IsSmall.{0} K] (hI : I.rlp = trivialFibrations SSet.{0})
    (hK : K.rlp = fibrations SSet.{0}) :
    let F := cofanFactorization R (chunkFactorizations T R hT
      isExcellentModelCategory_kan.allCofibrant I K hI hK).coproduct 1
    let D₀ := constFamily (CofanShape 1) Δ[0]
    let D₁ := constFamily (CofanShape 1) Δ[1]
    let ℓ := F.left 0
    let r := F.right
    D₀ ≠ D₁ ∧ σ (CofanShape 1) ∈ (D₀ ⟶[SSet.{0}] D₁).nonDegenerate 1 ∧
      (F.middle.map D₀ D₁).app _ (σ (CofanShape 1)) ∈
        ((ihom (F.middle.obj D₀)).obj (F.middle.obj D₁)).nonDegenerate 1 ∧
      ((pre (ℓ.component SSet.{0} D₀)).app _).app _
          ((F.middle.map D₀ D₁).app _ (σ (CofanShape 1))) =
        ((ihom Δ[0]).map (ℓ.component SSet.{0} D₁)).app _
          ((enrichedHomπ SSet.{0} D₀.obj D₁.obj (WithTerminal.of ⟨0⟩)).app _
            (σ (CofanShape 1))) ∧
      ((ihom (F.middle.obj D₀)).map (r.component SSet.{0} D₁)).app _
          ((F.middle.map D₀ D₁).app _ (σ (CofanShape 1))) =
        ((pre (r.component SSet.{0} D₀)).app _).app _
          ((enrichedHomπ SSet.{0} D₀.obj D₁.obj WithTerminal.star).app _
            (σ (CofanShape 1))) := by
  intro F D₀ D₁ ℓ r
  refine ⟨constFamily_ne _ WithTerminal.star, σ_nonDegenerate _ WithTerminal.star,
    map_σ_nonDegenerate F.middle ℓ r ((F.factors D₁ 0).trans rfl), ?_, ?_⟩
  · simp only [σ, ← SSet.yonedaEquiv_comp]
    exact congrArg (fun f ↦ SSet.yonedaEquiv (σMap _ ≫ f)) (leg_naturality ℓ D₀ D₁).symm
  · simp only [σ, ← SSet.yonedaEquiv_comp]
    exact congrArg (fun f ↦ SSet.yonedaEquiv (σMap _ ≫ f)) (leg_naturality r D₀ D₁)

/-- The inputs of `chunkFactorizations` exist for `sSet`: a model compatible tensor with
cotensors, and small generating sets of cofibrations and trivial cofibrations. -/
example : ∃ (T : EnrichedTensors SSet.{0} SSet.{0}) (_ : EnrichedCotensors SSet.{0} SSet.{0}),
    T.IsModelCompatible ∧ ∃ (I K : MorphismProperty SSet.{0}) (_ : MorphismProperty.IsSmall.{0} I)
      (_ : MorphismProperty.IsSmall.{0} K),
      I.rlp = trivialFibrations SSet.{0} ∧ K.rlp = fibrations SSet.{0} := by
  have hS := isExcellentModelCategory_kan.{0}
  have hAe : IsEnrichedModelCategory SSet.{0} SSet.{0} := isEnrichedModelCategory_self
  have hA : IsCombinatorialModelCategory.{0} SSet.{0} :=
    ⟨hS.isLocallyPresentable, hS.exists_cofibrationGenerators,
      hS.exists_trivialCofibrationGenerators⟩
  obtain ⟨T⟩ := hAe.tensored
  obtain ⟨R⟩ := hAe.cotensored
  obtain ⟨I, K, hIs, hKs, -, -, hI, hK⟩ := hA.exists_generators
  exact ⟨T, R, (T.isLeftQuillenBifunctor_iff R).1 (hAe.tensor T), I, K, hIs, hKs, hI, hK⟩

end

end HigherToposTheory.Examples.ChunkFactorizationNaturality
