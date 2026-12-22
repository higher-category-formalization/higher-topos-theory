module

public import HigherToposTheory.Chapter4.StrictEnrichedPresentedRestriction
import all HigherToposTheory.Chapter4.StrictEnrichedDiagramSimplicialChunk
import all HigherToposTheory.Chapter4.StrictEnrichedChunkEvaluationDescent

set_option backward.isDefEq.respectTransparency false

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.StrictSimplicialDiagrams
open JoyalBergner HigherToposTheory.EnrichedChunkPathObject
open scoped Simplicial MonoidalCategory

namespace HigherToposTheory.StrictSimplicialDiagrams


noncomputable section

universe s a h

attribute [local instance] kanQuillenModelCategory

variable {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory SSet.{s} A]
  [ModelCategory A] [IsLocallyPresentable.{s} A] [LocallySmall.{s} A]
  (C : SmallSimplicialCategory.{s}) [ModelCategory SmallSimplicialCategory.{s}]
  (T : EnrichedTensors SSet.{s} A) (R₀ : EnrichedCotensors SSet.{s} A) (hT : T.IsModelCompatible)
  (M : ProjectiveModel C T)
  (I J : MorphismProperty A) [IsSmall.{s} I] [IsSmall.{s} J]
  (hI : I.rlp = trivialFibrations A) (hJ : J.rlp = fibrations A)
  (hC : cofibrations SmallSimplicialCategory.{s} = weakSaturation.{s} bergnerGenerators)

local notation "D" => CofibrantObject.HoCat.resolutionObj C
local notation "p" => CofibrantObject.HoCat.pResolutionObj C
private abbrev RepleteSourceDiagram (C : SmallSimplicialCategory.{s})
    (U : ObjectProperty A) : Type (max s a) :=
  EnrichedFunctor SSet.{s} (CofibrantObject.HoCat.resolutionObj C : SmallSimplicialCategory.{s}) (BifibrantChunk U)

-- The ambient values are required to live in the localization-replete support.
omit [LocallySmall.{s} A] in
include M hC in
private theorem replete_descent (U : ObjectProperty A)
    (hU : ∀ X Y, U X → Nonempty ((weakEquivalences A).Q.obj X ≅ (weakEquivalences A).Q.obj Y) → U Y) :
    hasChunkRepresentativesAfterReplacement T R₀ hT I J hI hJ C U := by
  let Ms := projectiveModel D T R₀ hT I J hI hJ
  let := Ms.model
  unfold hasChunkRepresentativesAfterReplacement
  intro E q Qs G
  obtain ⟨F, ⟨e⟩⟩ := exists_projectiveDiagram_of_bergnerCofibrantReplacement
    T R₀ C hC hT I J hI hJ Ms M (underlyingDiagram G)
  refine ⟨F, ?_, ⟨e⟩⟩
  have hp : bergnerGenerators.rlp (p : D ⟶ C) := by
    rw [← rlp_weakSaturation.{s}, ← hC, cofibrations_rlp]
    exact mem_trivialFibrations _
  have hs := ((bergnerGenerators_rlp_iff _).1 hp).1
  intro x
  obtain ⟨y, rfl⟩ := hs x
  let Q₀ := (weakEquivalences A).Q
  let ev := EnrichedFunctorCategory.evaluation (V := SSet.{s}) (C := (D : SmallSimplicialCategory.{s})) (A := A) y
  have hi : (weakEquivalences _).IsInvertedBy (ev ⋙ Q₀) := by
    intro X Y f hf
    apply Localization.inverts Q₀ (weakEquivalences A)
    exact (Ms.weakEquivalences_eq ▸ hf : EnrichedFunctorCategory.diagramWeakEquivalences f) y
  let φ := Localization.lift (ev ⋙ Q₀) hi Qs
  let j := Localization.fac (ev ⋙ Q₀) hi Qs
  exact hU (G.obj y).obj _ (G.obj y).property.1
    ⟨(j.app (underlyingDiagram G)).symm ≪≫ φ.mapIso e.symm ≪≫ j.app _⟩

variable {U : ObjectProperty A}
  (pick : RepleteSourceDiagram C U → EnrichedFunctorCategory SSet.{s} C A)

private def descOutputs (V : Set A) : Set A :=
  ⋃ G : {G : RepleteSourceDiagram C U // ∀ x, (G.obj x).obj ∈ V},
    Set.range fun j : C ↦ (pick G.val).toEnrichedFunctor.obj j

omit [IsLocallyPresentable.{s} A] [LocallySmall.{s} A] in
private theorem descOutputs_monotone : Monotone (descOutputs C pick) := by
  intro V W h x hx
  obtain ⟨G, ⟨j, rfl⟩⟩ := Set.mem_iUnion.1 hx
  exact Set.mem_iUnion.2 ⟨⟨G.val, fun j ↦ h (G.property j)⟩, ⟨j, rfl⟩⟩

omit [IsLocallyPresentable.{s} A] [LocallySmall.{s} A] in
private theorem descOutputs_small (V : Set A) [Small.{s} V] :
    Small.{s} (descOutputs C pick V) := by
  let Obj := {x : BifibrantChunk U // x.obj ∈ V}
  have : Small.{s} Obj := small_of_injective (f := fun x ↦ (⟨x.val.obj, x.property⟩ : V))
    (fun _ _ e ↦ Subtype.ext (ObjectProperty.FullSubcategory.ext (congrArg Subtype.val e)))
  let Code := Σ obj : (D : SmallSimplicialCategory.{s}) → Obj, ∀ x y : (D : SmallSimplicialCategory.{s}), (x ⟶[SSet.{s}] y) ⟶
    ((obj x).val ⟶[SSet.{s}] (obj y).val)
  let encode (G : {G : RepleteSourceDiagram C U // ∀ x, (G.obj x).obj ∈ V}) : Code :=
    ⟨fun x ↦ ⟨G.val.obj x, G.property x⟩, G.val.map⟩
  have hencode : Function.Injective encode := by
    rintro ⟨⟨o₁, m₁, i₁, c₁⟩, hv₁⟩ ⟨⟨o₂, m₂, i₂, c₂⟩, hv₂⟩ e
    obtain ⟨ho, hm⟩ := Sigma.mk.inj_iff.mp e
    change (fun x ↦ (⟨o₁ x, hv₁ x⟩ : Obj)) = (fun x ↦ ⟨o₂ x, hv₂ x⟩) at ho
    have ho' : o₁ = o₂ := funext fun x ↦ congrArg Subtype.val (congrFun ho x)
    subst o₂
    cases eq_of_heq hm
    rfl
  have : Small.{s} {G : RepleteSourceDiagram C U // ∀ x, (G.obj x).obj ∈ V} := small_of_injective hencode
  unfold descOutputs
  infer_instance

omit [IsLocallyPresentable.{s} A] [LocallySmall.{s} A] in
private theorem descOutputs_support {κ : Cardinal.{s}} (hD : HasCardinalLT (D : SmallSimplicialCategory.{s}) κ)
    (V : Set A) (x : A) (hx : x ∈ descOutputs C pick V) :
    ∃ B : Set A, B ⊆ V ∧ HasCardinalLT B κ ∧ x ∈ descOutputs C pick B := by
  obtain ⟨G, ⟨j, rfl⟩⟩ := Set.mem_iUnion.1 hx
  let B := Set.range fun d : (D : SmallSimplicialCategory.{s}) ↦ (G.val.obj d).obj
  refine ⟨B, ?_, ?_, Set.mem_iUnion.2 ⟨⟨G.val, fun d ↦ ⟨d, rfl⟩⟩, ⟨j, rfl⟩⟩⟩
  · rintro _ ⟨d, rfl⟩
    exact G.property d
  · exact hD.of_surjective (fun d ↦ (⟨(G.val.obj d).obj, ⟨d, rfl⟩⟩ : B))
      (fun ⟨v, ⟨y, hy⟩⟩ ↦ ⟨y, Subtype.ext hy⟩)

variable
  (hW : weakEquivalences SmallSimplicialCategory.{s} = bergnerWeakEquivalences)
  {S : SSet.{s}} (f : coherentRealization.obj S ⟶ C) (hf : bergnerWeakEquivalences f)

include hT I J hI hJ hC hW hf in
public theorem repleteRestriction_of_bounds
    (U : ObjectProperty A) (K₀ : SimplicialChunk U)
    (KC : letI := M.model; SimplicialChunk (diagramsIn C U))
    (hU : ∀ X Y, U X → Nonempty ((weakEquivalences A).Q.obj X ≅ (weakEquivalences A).Q.obj Y) → U Y)
    {κ : Cardinal.{s}} [Fact κ.IsRegular]
    (hUnit : HasCardinalLT (Option ℕ × Unit) κ) (hIndex : HasCardinalLT (Option ℕ × C) κ)
    (hResolution : HasCardinalLT (D : SmallSimplicialCategory.{s}) κ)
    (hShape : ∀ n : SimplexCategory,
      HasCardinalLT (((SSet.uliftFunctor.{a, s}).obj S ⊗ Δ[n.len]).obj (Opposite.op ⦋0⦌))
        (Cardinal.lift.{a} κ)) :
    SimplicialMap.IsCategoricalEquivalence (projectiveBifibrantRestriction C T R₀ M U f) := by
  let := M.model
  let indices : Unit → SmallSimplicialCategory.{s} := fun _ ↦ C
  let models : ∀ t, ProjectiveModel (indices t) T := fun _ ↦ M
  let factorizations := fun t ↦ letI := (models t).model; KC.factorizations.toChunkFactorizations
  let core := simultaneousChunkStep indices models K₀.factorizations.toChunkFactorizations factorizations
  have hex := replete_descent C T R₀ hT M I J hI hJ hC U hU
  unfold hasChunkRepresentativesAfterReplacement at hex
  dsimp only at hex
  choose pick hp hq using hex
  let step (V : Set A) := core V ∪ descOutputs C pick V
  let Stage := {B : Set A // B ⊆ Set.ofPred U ∧ Small.{s} B ∧ step B ⊆ B}
  have hm : Monotone step := fun _ _ h ↦ Set.union_subset_union
    (simultaneousChunkStep_monotone indices models K₀.factorizations.toChunkFactorizations
      factorizations h) (descOutputs_monotone C pick h)
  have he (V : Set A) : V ⊆ step V := fun _ h ↦ Or.inl (Or.inl (Or.inl h))
  have hs (V : Set A) (hV : Small.{s} V) : Small.{s} (step V) := by
    let := hV
    have : Small.{s} (core V) :=
      small_simultaneousChunkStep.{s, a, h, s, 0} indices models K₀.factorizations.toChunkFactorizations
        factorizations V
    have : Small.{s} (descOutputs C pick V) := descOutputs_small C pick V
    dsimp only [step]
    infer_instance
  have hb (V : Set A) (x : A) (hx : x ∈ step V) :
      ∃ B : Set A, B ⊆ V ∧ HasCardinalLT B κ ∧ x ∈ step B := by
    rcases hx with hx | hx
    · obtain ⟨B, hBV, hB, hxB⟩ := simultaneousChunkStep_support indices models
        K₀.factorizations.toChunkFactorizations factorizations hUnit (fun _ ↦ hIndex) V x hx
      exact ⟨B, hBV, hB, Or.inl hxB⟩
    · obtain ⟨B, hBV, hB, hxB⟩ := descOutputs_support C pick hResolution V x hx
      exact ⟨B, hBV, hB, Or.inr hxB⟩
  have hbase (V : Set A) := chunkOutputs_subset_iff
    K₀.factorizations.toChunkFactorizations (fun (Y : A) (_ : Unit) ↦ Y) V
  have hdiag (V : Set A) := chunkOutputs_subset_iff
    KC.factorizations.toChunkFactorizations (fun G j ↦ G.toEnrichedFunctor.obj j) V
  have hu : step (Set.ofPred U) ⊆ Set.ofPred U := by
    intro Y hY
    rcases hY with ((hY | hY) | hY) | hY
    · exact hY
    · exact (hbase _).2 (fun b fan hc hb _ ↦ K₀.closed b fan (hc ()) (fun l ↦ hb l ())) hY
    · obtain ⟨t, hy⟩ := Set.mem_iUnion.1 hY
      cases t
      exact (hdiag _).2 KC.closed hy
    · obtain ⟨G, ⟨j, rfl⟩⟩ := Set.mem_iUnion.1 hY
      exact hp G.val j
  let : IsCardinalFiltered Stage κ := isCardinalFiltered_small_closed_subsets step hm he hs hb hu
  have hc := iUnion_small_closed_subsets step hm he hs hb hu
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
  let V (B : ULift.{s} Stage) : ObjectProperty A := fun x ↦ x ∈ B.down.val
  have hSmall (B : ULift.{s} Stage) : Small.{s} (V B).FullSubcategory := by
    let : Small.{s} B.down.val := B.down.property.2.1
    exact small_of_injective (f := fun x : (V B).FullSubcategory ↦
      (⟨x.obj, x.property⟩ : B.down.val))
      (fun _ _ e ↦ ObjectProperty.FullSubcategory.ext (congrArg Subtype.val e))
  have hCover (x : A) (hx : U x) : ∃ i, V i x := by
    have hx' : x ∈ ⋃ B : Stage, B.val := hc.symm ▸ hx
    obtain ⟨B, hB⟩ := Set.mem_iUnion.1 hx'
    exact ⟨ULift.up B, hB⟩
  have hIndex' : HasCardinalLT C (Cardinal.lift.{a} κ) :=
    (hasCardinalLT_lift_iff _ κ).2
      (hIndex.of_injective (fun x : C ↦ (none, x)) (fun _ _ e ↦ congrArg Prod.snd e))
  have K (B : ULift.{s} Stage) : SimplicialChunk (V B) := by
    refine ⟨K₀.factorizations, fun b fan hc hb ↦ ?_⟩
    exact (hbase B.down.val).1 (fun _ h ↦ B.down.property.2.2 (Or.inl (Or.inl (Or.inr h))))
      b fan (fun _ ↦ hc) (fun l _ ↦ hb l) ()
  have K' (B : ULift.{s} Stage) : SimplicialChunk (diagramsIn C (V B)) :=
    ⟨KC.factorizations, (hdiag B.down.val).1
      (fun _ h ↦ B.down.property.2.2 (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨(), h⟩))))⟩
  have hdesc (B : ULift.{s} Stage) : hasChunkRepresentativesAfterReplacement T R₀ hT I J hI hJ C (V B) := by
    unfold hasChunkRepresentativesAfterReplacement
    intro E q Qs G
    let L := fullInclusion (P₁ := bifibrantObjects (V B)) (P₂ := bifibrantObjects U)
      (fun _ h ↦ ⟨B.down.property.1 h.1, h.2⟩)
    let G' : RepleteSourceDiagram C U := G.comp _ L
    have hg (x : (D : SmallSimplicialCategory.{s})) : (G'.obj x).obj ∈ B.down.val := (G.obj x).property.1
    have hEq : underlyingDiagram G' = underlyingDiagram G := by
      refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun x y ↦ ?_
      change ((G.map x y ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _ = G.map x y ≫ 𝟙 _
      simp only [Category.comp_id]
    refine ⟨pick G', fun j ↦ B.down.property.2.2 (Or.inr
      (Set.mem_iUnion.2 ⟨⟨G', hg⟩, ⟨j, rfl⟩⟩)), ?_⟩
    rw [← hEq]
    exact hq G'
  apply bifibrantRestriction_isCategoricalEquivalence_of_cover C
    (ProjectiveModel.bifibrant_evaluation C T R₀ M) f V (fun _ _ h ↦ h) U
      (fun B ↦ B.down.property.1) hCover hIndex' hShape
  intro B
  let := hSmall B
  exact projectiveBifibrantRestriction_isCategoricalEquivalence_of_indexRepresentatives
    C T R₀ hT M I J hI hJ hC hW f hf (V B) (K B) (K' B) (hdesc B)


include hT I J hI hJ hC hW hf in
/-- The replete support comparison retains the original ambient sizes.
Stages close under the chosen representatives only at the fixed index. -/
public theorem repleteRestriction
    (U : ObjectProperty A) (K₀ : SimplicialChunk U)
    (KC : letI := M.model; SimplicialChunk (diagramsIn C U))
    (hU : ∀ X Y, U X → Nonempty ((weakEquivalences A).Q.obj X ≅ (weakEquivalences A).Q.obj Y) → U Y) :
    SimplicialMap.IsCategoricalEquivalence (projectiveBifibrantRestriction C T R₀ M U f) := by
  let Support := Option ℕ × ((Unit ⊕ C) ⊕ ((D : SmallSimplicialCategory.{s}) ⊕ S _⦋0⦌))
  obtain ⟨κ, hκ, hSupport⟩ := HasCardinalLT.exists_regular_cardinal.{s} Support
  let : Fact κ.IsRegular := ⟨hκ⟩
  have hUnit : HasCardinalLT (Option ℕ × Unit) κ :=
    hSupport.of_injective (fun x ↦ (x.1, Sum.inl (Sum.inl x.2)))
      (Function.Injective.prodMap Function.injective_id
        (Sum.inl_injective.comp Sum.inl_injective))
  have hIndex : HasCardinalLT (Option ℕ × C) κ :=
    hSupport.of_injective (fun x ↦ (x.1, Sum.inl (Sum.inr x.2)))
      (Function.Injective.prodMap Function.injective_id
        (Sum.inl_injective.comp Sum.inr_injective))
  have hResolution : HasCardinalLT (D : SmallSimplicialCategory.{s}) κ :=
    hSupport.of_injective (fun x ↦ (none, Sum.inr (Sum.inl x)))
      (fun _ _ e ↦ Sum.inl.inj (Sum.inr.inj (congrArg Prod.snd e)))
  refine repleteRestriction_of_bounds C T R₀ hT M I J hI hJ hC hW f hf
    U K₀ KC hU hUnit hIndex hResolution (fun n ↦ ?_)
  apply (hasCardinalLT_lift_iff _ κ).2
  change HasCardinalLT
    (ULift.{a} (S _⦋0⦌) × (Δ[n.len] : SSet.{max a s}) _⦋0⦌) κ
  apply hSupport.of_injective
    (fun x ↦ (some (SSet.stdSimplex.obj₀Equiv x.2).val, Sum.inr (Sum.inr x.1.down)))
  intro x y e
  exact Prod.ext (ULift.ext (Sum.inr.inj (Sum.inr.inj (congrArg (fun z : Support ↦ z.2) e))))
    (SSet.stdSimplex.obj₀Equiv.injective (Fin.ext (Option.some.inj (congrArg (fun z : Support ↦ z.1) e))))


include hT I J hI hJ hC hW hf in
/-- A localization-replete support is closed under the actual enriched
factorizations. In particular the construction applies to the full replete
support of the original representables and to the ambient category itself. -/
public theorem repleteRestriction_of_model
    (U : ObjectProperty A)
    (hU : ∀ X Y, U X → Nonempty ((weakEquivalences A).Q.obj X ≅ (weakEquivalences A).Q.obj Y) → U Y) :
    SimplicialMap.IsCategoricalEquivalence (projectiveBifibrantRestriction C T R₀ M U f) := by
  let F₀ := SimplicialArrowFactorization.chunkFactorizations T R₀ hT I J hI hJ
  let F₁ := SimplicialArrowFactorization.projectiveChunkFactorizations T R₀ C M I J hI hJ
  let Q := (weakEquivalences A).Q
  have compare {X Y : A} (g : X ⟶ Y) (hg : weakEquivalences A g) :
      Nonempty (Q.obj X ≅ Q.obj Y) := by
    have := Localization.inverts Q _ g hg
    exact ⟨asIso (Q.map g)⟩
  have K₀ : SimplicialChunk U := by
    refine ⟨F₀, ?_⟩
    intro outward fan hc _
    cases outward with
    | false =>
      let d := F₀.toChunkFactorizations.coproduct fan.coproductMap
      exact hU _ _ hc ⟨(compare d.p d.hp.2).some.symm⟩
    | true =>
      let d := F₀.toChunkFactorizations.product fan.productMap
      exact hU _ _ hc (compare d.i d.hi.2)
  let := M.model
  have KC : SimplicialChunk (diagramsIn C U) := by
    refine ⟨F₁, ?_⟩
    intro outward fan hc _ x
    cases outward with
    | false =>
      let d := F₁.toChunkFactorizations.coproduct fan.coproductMap
      have hp : EnrichedFunctorCategory.diagramWeakEquivalences d.p := M.weakEquivalences_eq ▸ d.hp.2
      exact hU _ _ (hc x) ⟨(compare (component d.p x) (hp x)).some.symm⟩
    | true =>
      let d := F₁.toChunkFactorizations.product fan.productMap
      have hi : EnrichedFunctorCategory.diagramWeakEquivalences d.i := M.weakEquivalences_eq ▸ d.hi.2
      exact hU _ _ (hc x) (compare (component d.i x) (hi x))
  exact repleteRestriction C T R₀ hT M I J hI hJ hC hW f hf U K₀ KC hU


end

end HigherToposTheory.StrictSimplicialDiagrams
