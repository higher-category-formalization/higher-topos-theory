module

public import HigherToposTheory.Chapter4.StrictEnrichedPresentedRestriction
import all HigherToposTheory.Chapter4.EnrichedChunkHomotopyClasses
import all HigherToposTheory.Chapter4.StrictEnrichedChunkEvaluationDescent

/-!
# Filtered covers by chunks with supported projective descent

The corrected [HTT Proposition 4.2.4.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=276)
uses the literal restriction from the coherent nerve of the projectively
bifibrant strict diagrams to the functor simplicial set on the original lifted
shape. At an arbitrary small index it applies to a `C`-chunk saturated under
isomorphism in the ambient model localization, including the whole ambient
category. The cover by small chunks chooses descended representatives on
literal ambient diagrams, independently of membership proofs.

The cofibrant-index clause
`projectiveBifibrantRestriction_isCategoricalEquivalence_of_cofibrantIndex`
allows arbitrary `C`-chunks. [Hub erratum #3400](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3400)
gives the paper counterexample to the printed arbitrary-index, arbitrary-chunk
scope of Proposition 4.2.4.4 and Corollary A.3.4.14. The separate Lean check
of the counterexample covers the finite component-action obstruction.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty MonoidalCategory MonoidalClosed
open HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.EnrichedChunkPathObject
open HigherToposTheory.JoyalBergner
open scoped Simplicial

universe s a h

namespace HigherToposTheory.StrictSimplicialDiagrams

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] kanQuillenModelCategory

variable {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory SSet.{s} A] [ModelCategory A]
  [IsLocallyPresentable.{s} A] [LocallySmall.{s} A]
  (C : SmallSimplicialCategory.{s}) [ModelCategory SmallSimplicialCategory.{s}]
  (T : EnrichedTensors SSet.{s} A) (R : EnrichedCotensors SSet.{s} A) (hT : T.IsModelCompatible)
  (M : ProjectiveModel C T)
  (I J : MorphismProperty A) [IsSmall.{s} I] [IsSmall.{s} J]
  (hI : I.rlp = trivialFibrations A) (hJ : J.rlp = fibrations A)
  (hC : cofibrations SmallSimplicialCategory.{s} = weakSaturation.{s} bergnerGenerators)

local notation "X" => (CofibrantObject.HoCat.resolutionObj C : SmallSimplicialCategory)
local notation "p" => (CofibrantObject.HoCat.pResolutionObj C)
local notation "Src" => EnrichedFunctorCategory SSet X A
local notation "Dst" => EnrichedFunctorCategory SSet C A

include hC in
omit [LocallySmall.{s} A] in
private theorem supported_values_of_restriction_iso
    (U : ObjectProperty A)
    (hsat : ∀ Y Z, U Y →
      Nonempty ((weakEquivalences A).Q.obj Y ≅ (weakEquivalences A).Q.obj Z) → U Z)
    (G : Src) (F : Dst) (hG : diagramsIn X U G)
    (e : letI := (projectiveModel X T R hT I J hI hJ).model
         (weakEquivalences Src).Q.obj ((EnrichedFunctorCategory.restriction A p).obj F) ≅
           (weakEquivalences Src).Q.obj G) :
    diagramsIn C U F := by
  let N := projectiveModel X T R hT I J hI hJ
  let := N.model
  have hp : bergnerGenerators.rlp (p : X ⟶ C) := by
    rw [← rlp_weakSaturation.{s}, ← hC, cofibrations_rlp]
    exact mem_trivialFibrations _
  intro x
  obtain ⟨y, rfl⟩ := ((bergnerGenerators_rlp_iff _).1 hp).1 x
  let Q := (weakEquivalences A).Q
  let ev := evaluation (V := SSet.{s}) (C := X) (A := A) y
  have he : (weakEquivalences Src).IsInvertedBy (ev ⋙ Q) := by
    intro F₁ F₂ f hf
    exact Localization.inverts Q (weakEquivalences A) _
      ((show EnrichedFunctorCategory.diagramWeakEquivalences f from N.weakEquivalences_eq ▸ hf) y)
  let evQ := Localization.lift (ev ⋙ Q) he (weakEquivalences Src).Q
  let j := Localization.fac (ev ⋙ Q) he (weakEquivalences Src).Q
  exact hsat _ _ (hG y) ⟨(j.app G).symm ≪≫ evQ.mapIso e.symm ≪≫ j.app _⟩

section Values

variable {D E : SmallSimplicialCategory.{s}} {B : Set A}
  (descend : EnrichedFunctorCategory SSet.{s} D A → EnrichedFunctorCategory SSet.{s} E A)

omit [ModelCategory A] [IsLocallyPresentable.{s} A] [LocallySmall.{s} A]
  [ModelCategory SmallSimplicialCategory.{s}] in
private def representativeValues
    (descend : EnrichedFunctorCategory SSet.{s} D A → EnrichedFunctorCategory SSet.{s} E A)
    (B : Set A) : Set A :=
  ⋃ G : {G : EnrichedFunctorCategory SSet.{s} D A // diagramsIn D (fun z ↦ z ∈ B) G},
    Set.range (descend G.val).toEnrichedFunctor.obj

omit [ModelCategory A] [IsLocallyPresentable.{s} A] [LocallySmall.{s} A]
  [ModelCategory SmallSimplicialCategory.{s}] in
private theorem representativeValues_monotone : Monotone (representativeValues descend) := by
  intro B₁ B₂ h z hz
  obtain ⟨G, hz⟩ := Set.mem_iUnion.mp hz
  exact Set.mem_iUnion.mpr ⟨⟨G.val, fun y ↦ h (G.property y)⟩, hz⟩

omit [EnrichedOrdinaryCategory SSet.{s} A] [ModelCategory A] [IsLocallyPresentable.{s} A]
  [LocallySmall.{s} A] [ModelCategory SmallSimplicialCategory.{s}] in
private theorem small_chunkFullSubcategory (hB : Small.{s} B) :
    Small.{s} (ObjectProperty.FullSubcategory (fun (z : A) ↦ z ∈ B)) := by
  let := hB
  exact small_of_injective
    (f := fun z : ObjectProperty.FullSubcategory (fun (z : A) ↦ z ∈ B) ↦
      (⟨z.obj, z.property⟩ : B))
    (fun _ _ e ↦ ObjectProperty.FullSubcategory.ext (congrArg Subtype.val e))

omit [ModelCategory A] [IsLocallyPresentable.{s} A] [LocallySmall.{s} A]
  [ModelCategory SmallSimplicialCategory.{s}] in
private theorem representativeValues_small (hB : Small.{s} B) :
    Small.{s} (representativeValues descend B) := by
  let : LocallySmall.{s} SSet.{s} := ⟨fun _ _ ↦ inferInstance⟩
  let := small_chunkFullSubcategory hB
  let : Small.{s} {G : EnrichedFunctorCategory SSet.{s} D A // diagramsIn D (fun z ↦ z ∈ B) G} :=
    smallStrictDiagramsWithValues.{s,a,h,s,s} (V := SSet.{s}) (C := (D : Type s)) (fun z ↦ z ∈ B)
  unfold representativeValues
  exact small_iUnion.{s} _

omit [ModelCategory A] [IsLocallyPresentable.{s} A] [LocallySmall.{s} A]
  [ModelCategory SmallSimplicialCategory.{s}] in
private theorem representativeValues_support {κ : Cardinal.{s}} (hX : HasCardinalLT D κ)
    {z : A} (hz : z ∈ representativeValues descend B) :
    ∃ W : Set A, W ⊆ B ∧ HasCardinalLT W κ ∧ z ∈ representativeValues descend W := by
  obtain ⟨G, hz⟩ := Set.mem_iUnion.mp hz
  let support := Set.range G.val.toEnrichedFunctor.obj
  refine ⟨support, Set.range_subset_iff.mpr G.property, ?_,
    Set.mem_iUnion.mpr ⟨⟨G.val, fun y ↦ ⟨y, rfl⟩⟩, hz⟩⟩
  exact hX.of_surjective (Set.rangeFactorization G.val.toEnrichedFunctor.obj)
    Set.rangeFactorization_surjective

end Values

include hT hI hJ hC in
private theorem projectiveBifibrantRestriction_of_saturatedChunk_cardinalBounds
    (hW : weakEquivalences SmallSimplicialCategory.{s} = bergnerWeakEquivalences)
    {S : SSet.{s}} (f : coherentRealization.obj S ⟶ C) (hf : bergnerWeakEquivalences f)
    (U : ObjectProperty A)
    (hsat : ∀ Y Z, U Y →
      Nonempty ((weakEquivalences A).Q.obj Y ≅ (weakEquivalences A).Q.obj Z) → U Z)
    (K₀ : SimplicialChunk U)
    (KC : letI := M.model; SimplicialChunk (diagramsIn C U))
    {κ : Cardinal.{s}} [Fact κ.IsRegular]
    (hUnit : HasCardinalLT (Option ℕ × Unit) κ)
    (hIndex : HasCardinalLT (Option ℕ × C) κ) (hX : HasCardinalLT X κ)
    (hShape : ∀ n : SimplexCategory,
      HasCardinalLT (((SSet.uliftFunctor.{a, s}).obj S ⊗ Δ[n.len]).obj (Opposite.op ⦋0⦌))
        (Cardinal.lift.{a} κ)) :
    SimplicialMap.IsCategoricalEquivalence (projectiveBifibrantRestriction C T R M U f) := by
  let N := projectiveModel X T R hT I J hI hJ
  let := M.model
  let := N.model
  choose descend hdesc using
    (exists_projectiveDiagram_of_bergnerCofibrantReplacement T R C hC hT I J hI hJ N M)
  let indices : Unit → SmallSimplicialCategory.{s} := fun _ ↦ C
  let (t : Unit) : Small.{s} (indices t : Type s) := inferInstanceAs (Small.{s} C)
  let models : ∀ t, ProjectiveModel (indices t) T := fun _ ↦ M
  let factors := fun t ↦ letI := (models t).model; KC.factorizations.toChunkFactorizations
  let factorStep := simultaneousChunkStep indices models K₀.factorizations.toChunkFactorizations factors
  let step (B : Set A) := factorStep B ∪ representativeValues descend B
  have hmono : Monotone step := fun _ _ h ↦
    Set.union_subset_union
      (simultaneousChunkStep_monotone indices models K₀.factorizations.toChunkFactorizations factors h)
      (representativeValues_monotone descend h)
  have hincl (B : Set A) : B ⊆ step B := fun _ hz ↦ Or.inl (Or.inl (Or.inl hz))
  have hsmall (B : Set A) (hB : Small.{s} B) : Small.{s} (step B) := by
    let := hB
    let : Small.{s} (factorStep B) :=
      small_simultaneousChunkStep.{s,a,h,s} indices models K₀.factorizations.toChunkFactorizations factors B
    let := representativeValues_small descend hB
    exact small_union (factorStep B) (representativeValues descend B)
  have hsupp (B : Set A) (z : A) (hz : z ∈ step B) :
      ∃ D : Set A, D ⊆ B ∧ HasCardinalLT D κ ∧ z ∈ step D := by
    rcases hz with hz | hz
    · obtain ⟨D, hDB, hD, hzD⟩ := simultaneousChunkStep_support indices models
        K₀.factorizations.toChunkFactorizations factors hUnit (fun _ ↦ hIndex) B z hz
      exact ⟨D, hDB, hD, Or.inl hzD⟩
    · obtain ⟨D, hDB, hD, hzD⟩ := representativeValues_support descend hX hz
      exact ⟨D, hDB, hD, Or.inr hzD⟩
  have hStable : step (Set.ofPred U) ⊆ Set.ofPred U := by
    intro z hz
    rcases hz with ((hz | hz) | hz) | hz
    · exact hz
    · obtain ⟨outward, hz⟩ := Set.mem_iUnion.mp hz
      obtain ⟨q, j, rfl⟩ := Set.mem_iUnion.mp hz
      obtain ⟨hc, hb⟩ := (q.val.support_subset_iff (fun (y : A) (_ : Unit) ↦ y) _).1 q.property
      exact K₀.closed outward q.val (hc ()) (fun l ↦ hb l ())
    · obtain ⟨t, hz⟩ := Set.mem_iUnion.mp hz
      cases t
      obtain ⟨outward, hz⟩ := Set.mem_iUnion.mp hz
      obtain ⟨q, j, rfl⟩ := Set.mem_iUnion.mp hz
      obtain ⟨hc, hb⟩ :=
        (q.val.support_subset_iff (fun (F : Dst) x ↦ F.toEnrichedFunctor.obj x) _).1 q.property
      exact KC.closed outward q.val hc hb j
    · obtain ⟨G, hz⟩ := Set.mem_iUnion.mp hz
      obtain ⟨x, rfl⟩ := hz
      exact supported_values_of_restriction_iso C T R hT I J hI hJ hC U hsat G.val
        (descend G.val) G.property (Classical.choice (hdesc G.val)) x
  let Stage := {B : Set A // B ⊆ Set.ofPred U ∧ Small.{s} B ∧ step B ⊆ B}
  let : IsCardinalFiltered Stage κ :=
    isCardinalFiltered_small_closed_subsets step hmono hincl hsmall hsupp hStable
  have hcover := iUnion_small_closed_subsets step hmono hincl hsmall hsupp hStable
  let : Fact (Cardinal.lift.{a} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  let : IsCardinalFiltered (ULift.{s} Stage) (Cardinal.lift.{a} κ) := by
    constructor
    intro _ _ F hF
    let g := ULift.down ∘ F.obj
    have hg := (hasCardinalLT_lift_iff _ κ).mp (hasCardinalLT_of_hasCardinalLT_arrow hF)
    refine ⟨{ pt := ULift.up (IsCardinalFiltered.max g hg)
              ι.app x := homOfLE ?_ }⟩
    change g x ≤ IsCardinalFiltered.max g hg
    exact leOfHom (IsCardinalFiltered.toMax g hg x)
  let V (B : ULift.{s} Stage) : ObjectProperty A := fun z ↦ z ∈ B.down.val
  have hK₀ (B : ULift.{s} Stage) : SimplicialChunk (V B) := by
    refine ⟨K₀.factorizations, fun outward q hc hb ↦ B.down.property.2.2 ?_⟩
    have hq := (q.support_subset_iff (fun (z : A) (_ : Unit) ↦ z) B.down.val).2
      ⟨fun _ ↦ hc, fun l _ ↦ hb l⟩
    exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr
      ⟨outward, Set.mem_iUnion.mpr ⟨⟨q, hq⟩, (), rfl⟩⟩)))
  have hKC (B : ULift.{s} Stage) : SimplicialChunk (diagramsIn C (V B)) := by
    refine ⟨KC.factorizations, fun outward q hc hb x ↦ B.down.property.2.2 ?_⟩
    have hq := (q.support_subset_iff (fun (F : Dst) x ↦ F.toEnrichedFunctor.obj x) B.down.val).2 ⟨hc, hb⟩
    exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨(), Set.mem_iUnion.mpr
      ⟨outward, Set.mem_iUnion.mpr ⟨⟨q, hq⟩, x, rfl⟩⟩⟩))
  apply bifibrantRestriction_isCategoricalEquivalence_of_cover C
    (ProjectiveModel.bifibrant_evaluation C T R M) f V (fun _ _ h ↦ h) U
    (fun B ↦ B.down.property.1) (κ := Cardinal.lift.{a} κ)
  · intro z hz
    have hz' : z ∈ ⋃ B : Stage, B.val := hcover.symm ▸ hz
    obtain ⟨B, hB⟩ := Set.mem_iUnion.mp hz'
    exact ⟨ULift.up B, hB⟩
  · exact (hasCardinalLT_lift_iff _ κ).2
      (hIndex.of_injective (fun x : C ↦ (none, x)) (fun _ _ e ↦ congrArg Prod.snd e))
  · exact hShape
  · intro B
    let := small_chunkFullSubcategory B.down.property.2.1
    apply projectiveBifibrantRestriction_isCategoricalEquivalence_of_indexRepresentatives
      C T R hT M I J hI hJ hC hW f hf (V B) (hK₀ B) (hKC B)
    unfold hasChunkRepresentativesAfterReplacement
    intro _ _ _ G
    let g : {G : Src // diagramsIn X (V B) G} :=
      ⟨underlyingDiagram G, fun x ↦ (G.obj x).property.1⟩
    exact ⟨descend g.val, fun x ↦ B.down.property.2.2 (Or.inr
      (Set.mem_iUnion.mpr ⟨g, ⟨x, rfl⟩⟩)), hdesc g.val⟩

include hT hI hJ hC in
/-- Corrected HTT Proposition 4.2.4.4 for an arbitrary small simplicial index
and a `C`-chunk saturated under isomorphism in the ambient model localization.
The comparison uses the supplied Bergner equivalence, projective model and
the enriched factorization choices `K₀` and `KC`. See
[Hub erratum #3400](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3400). -/
theorem projectiveBifibrantRestriction_isCategoricalEquivalence_of_saturatedChunk
    (hW : weakEquivalences SmallSimplicialCategory.{s} = bergnerWeakEquivalences)
    {S : SSet.{s}} (f : coherentRealization.obj S ⟶ C) (hf : bergnerWeakEquivalences f)
    (U : ObjectProperty A)
    (hsat : ∀ Y Z, U Y →
      Nonempty ((weakEquivalences A).Q.obj Y ≅ (weakEquivalences A).Q.obj Z) → U Z)
    (K₀ : SimplicialChunk U)
    (KC : letI := M.model; SimplicialChunk (diagramsIn C U)) :
    SimplicialMap.IsCategoricalEquivalence (projectiveBifibrantRestriction C T R M U f) := by
  let Support := Option ℕ × (((Unit ⊕ C) ⊕ X) ⊕ S.obj (Opposite.op ⦋0⦌))
  obtain ⟨κ, hκ, hSupport⟩ := HasCardinalLT.exists_regular_cardinal.{s} Support
  let : Fact κ.IsRegular := ⟨hκ⟩
  have hLeft : HasCardinalLT (Option ℕ × ((Unit ⊕ C) ⊕ X)) κ :=
    hSupport.of_injective (fun x ↦ (x.1, Sum.inl x.2))
      (Function.Injective.prodMap Function.injective_id Sum.inl_injective)
  have hUC : HasCardinalLT (Option ℕ × (Unit ⊕ C)) κ :=
    hLeft.of_injective (fun x ↦ (x.1, Sum.inl x.2))
      (Function.Injective.prodMap Function.injective_id Sum.inl_injective)
  have hUnit : HasCardinalLT (Option ℕ × Unit) κ :=
    hUC.of_injective (fun x ↦ (x.1, Sum.inl x.2))
      (Function.Injective.prodMap Function.injective_id Sum.inl_injective)
  have hIndex : HasCardinalLT (Option ℕ × C) κ :=
    hUC.of_injective (fun x ↦ (x.1, Sum.inr x.2))
      (Function.Injective.prodMap Function.injective_id Sum.inr_injective)
  have hX : HasCardinalLT X κ :=
    hLeft.of_injective (fun x ↦ (none, Sum.inr x))
      (fun _ _ e ↦ Sum.inr.inj (congrArg Prod.snd e))
  refine projectiveBifibrantRestriction_of_saturatedChunk_cardinalBounds
    C T R hT M I J hI hJ hC hW f hf U hsat K₀ KC hUnit hIndex hX (fun n ↦ ?_)
  apply (hasCardinalLT_lift_iff _ κ).2
  change HasCardinalLT
    (ULift.{a} (S.obj (Opposite.op ⦋0⦌)) × (Δ[n.len] : SSet.{max a s}).obj (Opposite.op ⦋0⦌)) κ
  apply hSupport.of_injective
    (fun x ↦ (some (SSet.stdSimplex.obj₀Equiv x.2).val, Sum.inr x.1.down))
  intro x y e
  exact Prod.ext (ULift.ext (Sum.inr.inj (congrArg (fun z : Support ↦ z.2) e)))
    (SSet.stdSimplex.obj₀Equiv.injective
      (Fin.ext (Option.some.inj (congrArg (fun z : Support ↦ z.1) e))))

include hT hI hJ hC in
/-- The whole-ambient specialization of corrected HTT Proposition 4.2.4.4
at an arbitrary small simplicial index. The ambient and projective enriched
factorizations are constructed from the supplied generating data. -/
theorem projectiveBifibrantRestriction_isCategoricalEquivalence_of_ambient
    (hW : weakEquivalences SmallSimplicialCategory.{s} = bergnerWeakEquivalences)
    {S : SSet.{s}} (f : coherentRealization.obj S ⟶ C) (hf : bergnerWeakEquivalences f) :
    SimplicialMap.IsCategoricalEquivalence
      (projectiveBifibrantRestriction C T R M (⊤ : ObjectProperty A) f) := by
  let K₀ : SimplicialChunk (⊤ : ObjectProperty A) :=
    ⟨SimplicialArrowFactorization.chunkFactorizations T R hT I J hI hJ, fun _ _ _ _ ↦ trivial⟩
  let := M.model
  let KC : SimplicialChunk (diagramsIn C (⊤ : ObjectProperty A)) :=
    ⟨SimplicialArrowFactorization.projectiveChunkFactorizations T R C M I J hI hJ,
      fun _ _ _ _ _ ↦ trivial⟩
  exact projectiveBifibrantRestriction_isCategoricalEquivalence_of_saturatedChunk
    C T R hT M I J hI hJ hC hW f hf ⊤ (fun _ _ _ _ ↦ trivial) K₀ KC

end

end HigherToposTheory.StrictSimplicialDiagrams
