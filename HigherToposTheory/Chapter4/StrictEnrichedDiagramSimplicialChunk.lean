module

public import HigherToposTheory.Chapter4.SimplicialChunk
public import HigherToposTheory.Chapter4.SimplicialChunkFactorizations

/-!
# Small simplicial chunks

HTT Definition A.3.4.9 and Lemma A.3.4.15, specialized to simplicial sets
([April 2017, printed pp. 888, 890–891](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=906)).
The ambient and projective clauses use the same enriched factorizations that
generate the enlargement. The coproduct right leg is a projective trivial
fibration, as in Definition A.3.4.1(b) and Hub #3278.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty
open HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.SimplicialArrowFactorization

universe s a h i w j

set_option autoImplicit false

namespace HigherToposTheory.StrictSimplicialDiagrams

noncomputable section

variable {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory SSet.{s} A] [ModelCategory A]

/-- A full subcategory with the enriched choices of Definition A.3.4.1.
Closure concerns the middle objects. The ambient products and coproducts
are used as endpoints. -/
structure SimplicialChunk (U : ObjectProperty A) where
  factorizations : EnrichedChunkFactorizations A
  closed : factorizations.toChunkFactorizations.IsClosed U

/-- The objects of the literal enriched diagram category with values in
the specified full subcategory of the ambient model category. -/
abbrev diagramsIn (C : SmallSimplicialCategory.{s}) (U : ObjectProperty A) :
    ObjectProperty (EnrichedFunctorCategory SSet.{s} C A) :=
  fun F ↦ ∀ x, U (F.toEnrichedFunctor.obj x)

namespace SimplicialChunk

variable {U : ObjectProperty A} (K : SimplicialChunk U)

/-- The factorization of the chosen product map, with both model classes
and membership of its actual middle object in the full subcategory. -/
def factorProduct (p : FiniteFan A true) (hc : U p.center) (hb : ∀ l, U (p.branch l)) :
    {d : MapFactorizationData (trivialCofibrations A) (fibrations A) p.productMap // U d.Z} :=
  ⟨K.factorizations.toChunkFactorizations.product p.productMap, K.closed true p hc hb⟩

/-- The factorization of the chosen coproduct map, with a trivial fibration
as its right leg and its actual middle object in the full subcategory. -/
def factorCoproduct (p : FiniteFan A false) (hc : U p.center) (hb : ∀ l, U (p.branch l)) :
    {d : MapFactorizationData (cofibrations A) (trivialFibrations A) p.coproductMap // U d.Z} :=
  ⟨K.factorizations.toChunkFactorizations.coproduct p.coproductMap, K.closed false p hc hb⟩

variable {J : Type j} [EnrichedCategory SSet.{s} J]
  (n : ℕ) (Y : Fin n → EnrichedFunctorCategory SSet.{s} J A)
  (X : EnrichedFunctorCategory SSet.{s} J A)

/-- The product choice acts on enriched families, with enriched natural
legs and all middle values in the given full subcategory. -/
def factorProductFamily (T : EnrichedTensors SSet.{s} A) (f : ∀ l, X ⟶ Y l)
    (hc : ∀ x, U (X.toEnrichedFunctor.obj x))
    (hb : ∀ l x, U ((Y l).toEnrichedFunctor.obj x)) :
    {d : FamilyFactorization (trivialCofibrations A) (fibrations A)
        (familyProductMap T n Y X f) // ∀ x, U (d.middle.toEnrichedFunctor.obj x)} :=
  ⟨productClause T n Y K.factorizations X f,
    fun x ↦ productClause_middle_mem T n Y K.factorizations U K.closed X f x
      (hc x) (fun l ↦ hb l x)⟩

/-- The coproduct choice acts on enriched families, with enriched natural
legs and all middle values in the given full subcategory. -/
def factorCoproductFamily (R : EnrichedCotensors SSet.{s} A) (f : ∀ l, Y l ⟶ X)
    (hc : ∀ x, U (X.toEnrichedFunctor.obj x))
    (hb : ∀ l x, U ((Y l).toEnrichedFunctor.obj x)) :
    {d : FamilyFactorization (cofibrations A) (trivialFibrations A)
        (familyCoproductMap R n Y X f) // ∀ x, U (d.middle.toEnrichedFunctor.obj x)} :=
  ⟨coproductClause R n Y K.factorizations X f,
    fun x ↦ coproductClause_middle_mem R n Y K.factorizations U K.closed X f x
      (hc x) (fun l ↦ hb l x)⟩

end SimplicialChunk

/-- Corestrict an enriched family of middle objects to the full subcategory,
using its original map on each simplicial hom. -/
@[expose] def middleIn {J : Type j} [EnrichedCategory SSet.{s} J]
    {X Y : EnrichedFunctorCategory SSet.{s} J A} {f : X ⟶ Y}
    {P Q : MorphismProperty A} (U : ObjectProperty A)
    (d : FamilyFactorization P Q f) (hd : ∀ x, U (d.middle.toEnrichedFunctor.obj x)) :
    EnrichedFunctor SSet.{s} J U.FullSubcategory where
  obj x := ⟨d.middle.toEnrichedFunctor.obj x, hd x⟩
  map := d.middle.toEnrichedFunctor.map
  map_id := d.middle.toEnrichedFunctor.map_id
  map_comp := d.middle.toEnrichedFunctor.map_comp

omit [Category.{h} A] [EnrichedOrdinaryCategory SSet.{s} A] [ModelCategory A] in
private theorem chunkOutputs_subset_iff {D : Type*} [Category* D] [ModelCategory D]
    {X : Type*} (F : ChunkFactorizations D) (value : D → X → A) (U : Set A) :
    chunkOutputs F value U ⊆ U ↔ F.IsClosed (fun G ↦ ∀ x, value G x ∈ U) := by
  constructor
  · intro h outward p hc hb x
    have hp := (p.support_subset_iff value U).2 ⟨hc, hb⟩
    exact h (Set.mem_iUnion.mpr ⟨outward, Set.mem_iUnion.mpr ⟨⟨p, hp⟩, ⟨x, rfl⟩⟩⟩)
  · intro h y hy
    obtain ⟨outward, hy⟩ := Set.mem_iUnion.mp hy
    obtain ⟨p, x, rfl⟩ := Set.mem_iUnion.mp hy
    obtain ⟨hc, hb⟩ := (p.val.support_subset_iff value U).1 p.property
    exact h outward p.val hc hb x

variable [LocallySmall.{w} A] [LocallySmall.{w} SSet.{s}]
  {ι : Type i} [Small.{w} ι] (C : ι → SmallSimplicialCategory.{s})
  [∀ t, Small.{w} (C t : Type s)]

/-- HTT A.3.4.15 for a combinatorial simplicial model category. The output
is small in the specified universe and has exactly the seed's essential
image in the original localization. It is an ambient chunk and a chunk
on every supplied literal projective diagram model. The proof also works
for tests without a cofibrancy hypothesis. -/
theorem exists_small_simultaneous_simplicial_chunks
    [IsLocallyPresentable.{s} A]
    (T : EnrichedTensors SSet.{s} A) (R : EnrichedCotensors SSet.{s} A)
    (hT : let := kanQuillenModelCategory.{s}; T.IsModelCompatible)
    (I K : MorphismProperty A) [IsSmall.{s} I] [IsSmall.{s} K]
    (hI : I.rlp = trivialFibrations A) (hK : K.rlp = fibrations A)
    (U : ObjectProperty A) [ObjectProperty.Small.{w} U] :
    let M := fun t ↦ projectiveModel (C t) T R hT I K hI hK
    ∃ V : ObjectProperty A, U ≤ V ∧ ObjectProperty.Small.{w} V ∧
      Nonempty (SimplicialChunk V) ∧
      (∀ t, let := (M t).model; Nonempty (SimplicialChunk (diagramsIn (C t) V))) ∧
      (V.ι ⋙ (weakEquivalences A).Q).essImage = (U.ι ⋙ (weakEquivalences A).Q).essImage := by
  let M := fun t ↦ projectiveModel (C t) T R hT I K hI hK
  have h := enrichedFactorizationResidual T R hT C M I K hI hK
  obtain ⟨F₀, F, V, hUV, hV, h₀, hF, hess⟩ :=
    exists_small_simultaneous_of_enriched_choices A C M h U
  refine ⟨V, hUV, hV, ⟨⟨F₀, h₀⟩⟩, ?_, hess⟩
  intro t
  let := (M t).model
  exact ⟨⟨F t, hF t⟩⟩

/-- The stage system used in the small-chunk reduction of HTT 4.2.4.4.
Inside a chunk with chosen ambient and projective operations, the small
subsets closed under those choices cover its objects and form a
`κ`-filtered inclusion poset. Each stage inherits both enriched choices
with the same middle objects and maps. -/
theorem small_simultaneous_chunk_cover
    {T : EnrichedTensors SSet.{s} A} (M : ∀ t, ProjectiveModel (C t) T)
    (U : ObjectProperty A) (F₀ : SimplicialChunk U)
    (F : ∀ t, let := (M t).model; SimplicialChunk (diagramsIn (C t) U))
    {κ : Cardinal.{w}} [Fact κ.IsRegular] (hUnit : HasCardinalLT (Option ℕ × Unit) κ)
    (hC : ∀ t, HasCardinalLT (Option ℕ × C t) κ) :
    let F' := fun t ↦ let := (M t).model; (F t).factorizations.toChunkFactorizations
    let step := simultaneousChunkStep C M F₀.factorizations.toChunkFactorizations F'
    let Stages := {B : Set A // B ⊆ Set.ofPred U ∧ Small.{w} B ∧ step B ⊆ B}
    IsCardinalFiltered Stages κ ∧ (⋃ B : Stages, B.val) = Set.ofPred U ∧
      ∀ B : Stages, Nonempty (SimplicialChunk (fun Y ↦ Y ∈ B.val)) ∧
        ∀ t, let := (M t).model
             Nonempty (SimplicialChunk (diagramsIn (C t) (fun Y ↦ Y ∈ B.val))) := by
  let F' := fun t ↦ let := (M t).model; (F t).factorizations.toChunkFactorizations
  let step := simultaneousChunkStep C M F₀.factorizations.toChunkFactorizations F'
  have hmono := simultaneousChunkStep_monotone C M F₀.factorizations.toChunkFactorizations F'
  have hincl (B : Set A) : B ⊆ step B := fun _ h ↦ Or.inl (Or.inl h)
  have hsmall (B : Set A) (hB : Small.{w} B) : Small.{w} (step B) :=
    small_simultaneousChunkStep C M F₀.factorizations.toChunkFactorizations F' B
  have hsupp := simultaneousChunkStep_support C M F₀.factorizations.toChunkFactorizations
    F' hUnit hC
  have hambient (B : Set A) := chunkOutputs_subset_iff
    F₀.factorizations.toChunkFactorizations (fun (Y : A) (_ : Unit) ↦ Y) B
  have hdiagram (t : ι) (B : Set A) :=
    let := (M t).model
    chunkOutputs_subset_iff (F' t) (fun G x ↦ G.toEnrichedFunctor.obj x) B
  have hU : step (Set.ofPred U) ⊆ Set.ofPred U := by
    intro Y hY
    rcases hY with (hY | hY) | hY
    · exact hY
    · exact (hambient _).mpr (fun b p hc hb _ ↦
        F₀.closed b p (hc ()) (fun l ↦ hb l ())) hY
    · obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hY
      let := (M t).model
      exact (hdiagram t _).mpr (F t).closed ht
  refine ⟨isCardinalFiltered_small_closed_subsets step hmono hincl hsmall hsupp hU,
    iUnion_small_closed_subsets step hmono hincl hsmall hsupp hU, ?_⟩
  intro B
  refine ⟨⟨⟨F₀.factorizations, ?_⟩⟩, ?_⟩
  · intro b p hc hb
    exact (hambient B.val).mp (fun _ h ↦ B.property.2.2 (Or.inl (Or.inr h)))
      b p (fun _ ↦ hc) (fun l _ ↦ hb l) ()
  · intro t
    let := (M t).model
    exact ⟨⟨(F t).factorizations, (hdiagram t B.val).mp
      (fun _ h ↦ B.property.2.2 (Or.inr (Set.mem_iUnion.mpr ⟨t, h⟩)))⟩⟩

end

end HigherToposTheory.StrictSimplicialDiagrams
