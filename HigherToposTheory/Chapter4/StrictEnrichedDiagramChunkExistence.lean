module

public import HigherToposTheory.Chapter4.StrictEnrichedDiagramChunkClosure
public import HigherToposTheory.Chapter4.StrictEnrichedDiagramModel
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Localization.Construction
public import Mathlib.CategoryTheory.ObjectProperty.Small
import HigherToposTheory.Chapter1.EnrichedDiagramPresentable
import HigherToposTheory.Chapter1.SmallObjectPreservation

/-!
# Simultaneous closure under projective factorizations

The finite families and small closure of HTT Lemma A.3.4.15 (printed pp. 890–891).
The coproduct map is factored by a projective cofibration followed by a
projective trivial fibration, as in Definition A.3.4.1(b) and Hub #3278.
-/

@[expose] public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty MonoidalCategory
open HigherToposTheory.EnrichedFunctorCategory

universe s a h w i b k x v

set_option autoImplicit false

namespace HigherToposTheory.StrictSimplicialDiagrams

noncomputable section

-- The coding argument for strict diagrams is from the checked #3059 donor.
private theorem smallEnrichedFunctors
    {V : Type v} [Category.{k} V] [MonoidalCategory V] [LocallySmall.{w} V]
    {C : Type s} {D : Type b} [EnrichedCategory V C] [EnrichedCategory V D]
    [Small.{w} C] [Small.{w} D] : Small.{w} (EnrichedFunctor V C D) := by
  let Code := Σ obj : C → D, ∀ x y : C, (x ⟶[V] y) ⟶ (obj x ⟶[V] obj y)
  let encode (F : EnrichedFunctor V C D) : Code := ⟨F.obj, F.map⟩
  apply small_of_injective (f := encode)
  rintro ⟨o₁, m₁, i₁, c₁⟩ ⟨o₂, m₂, i₂, c₂⟩ e
  change (Sigma.mk o₁ m₁ : Code) = (Sigma.mk o₂ m₂ : Code) at e
  obtain ⟨ho, hm⟩ := Sigma.mk.inj_iff.mp e
  subst o₂
  cases eq_of_heq hm
  rfl

/-- Strict enriched diagrams whose values lie in a small full subcategory
form a small type in the same universe. -/
theorem smallStrictDiagramsWithValues {V : Type v} [Category.{k} V] [MonoidalCategory V]
    [LocallySmall.{w} V] {C : Type s} [EnrichedCategory V C] [Small.{w} C]
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]
    (U : ObjectProperty A) [Small.{w} U.FullSubcategory] :
    Small.{w} {F : EnrichedFunctorCategory V C A // ∀ x, U (F.toEnrichedFunctor.obj x)} := by
  let lift (F : {F : EnrichedFunctorCategory V C A // ∀ x, U (F.toEnrichedFunctor.obj x)}) :
      EnrichedFunctor V C U.FullSubcategory :=
    { obj x := ⟨F.val.toEnrichedFunctor.obj x, F.property x⟩
      map := F.val.toEnrichedFunctor.map
      map_id := F.val.toEnrichedFunctor.map_id
      map_comp := F.val.toEnrichedFunctor.map_comp }
  let forget : EnrichedFunctor V U.FullSubcategory A :=
    { obj X := X.obj
      map _ _ := 𝟙 _
      map_id _ := Category.comp_id _
      map_comp X Y Z := by
        change eComp V X.obj Y.obj Z.obj ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp V X.obj Y.obj Z.obj
        simp }
  have h (F : {F : EnrichedFunctorCategory V C A // ∀ x, U (F.toEnrichedFunctor.obj x)}) :
      (lift F).comp V forget = F.val.toEnrichedFunctor := by
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
    change (F.val.toEnrichedFunctor.map x y ≫ 𝟙 _) ≫ 𝟙 _ = F.val.toEnrichedFunctor.map x y
    simp
  let := smallEnrichedFunctors (V := V) (C := C) (D := U.FullSubcategory)
  apply small_of_injective (f := lift)
  intro F G e
  apply Subtype.ext
  exact (h F).symm.trans ((congrArg (fun z ↦ z.comp V forget) e).trans (h G))

variable {A : Type a}

/-- A finite family of arrows with a common source (outward) or target
(inward). The case `n = 0` is included. -/
structure FiniteFan (D : Type b) [Category.{k} D] (outward : Bool) where
  n : ℕ
  center : D
  branch : Fin n → D
  leg (j : Fin n) :
    (if outward then center else branch j) ⟶ (if outward then branch j else center)

namespace FiniteFan

variable {D : Type b} [Category.{k} D] {X : Type x} {outward : Bool}

/-- The product map on the original family, including the terminal map. -/
def productMap [HasFiniteProducts D] (p : FiniteFan D true) :
    p.center ⟶ ∏ᶜ p.branch :=
  Pi.lift p.leg

/-- The coproduct map on the original family, including the initial map. -/
def coproductMap [HasFiniteCoproducts D] (p : FiniteFan D false) :
    ∐ p.branch ⟶ p.center :=
  Sigma.desc p.leg

/-- Only the values of the input diagrams are needed to enable this operation. -/
def support (p : FiniteFan D outward) (value : D → X → A) : Set A :=
  Set.range (fun j : Option (Fin p.n) × X ↦ value (j.1.elim p.center p.branch) j.2)

theorem center_mem_support (p : FiniteFan D outward) (value : D → X → A) (j : X) :
    value p.center j ∈ p.support value :=
  ⟨(none, j), rfl⟩

theorem branch_mem_support (p : FiniteFan D outward) (value : D → X → A)
    (l : Fin p.n) (j : X) : value (p.branch l) j ∈ p.support value :=
  ⟨(some l, j), rfl⟩

theorem support_subset_iff (p : FiniteFan D outward) (value : D → X → A) (U : Set A) :
    p.support value ⊆ U ↔
      (∀ j, value p.center j ∈ U) ∧ (∀ l j, value (p.branch l) j ∈ U) := by
  refine ⟨fun h ↦ ⟨fun j ↦ h (p.center_mem_support value j),
    fun l j ↦ h (p.branch_mem_support value l j)⟩, ?_⟩
  rintro ⟨hc, hb⟩ _ ⟨⟨l, j⟩, rfl⟩
  cases l with
  | none => exact hc j
  | some l => exact hb l j

private theorem hasCardinalLT_support (p : FiniteFan D outward) (value : D → X → A)
    {κ : Cardinal.{w}} (h : HasCardinalLT (Option ℕ × X) κ) :
    HasCardinalLT (p.support value) κ := by
  refine HasCardinalLT.of_surjective ?_ _ Set.rangeFactorization_surjective
  exact h.of_injective (fun j : Option (Fin p.n) × X ↦ (j.1.map Fin.val, j.2))
    (Function.Injective.prodMap (Option.map_injective Fin.val_injective) Function.injective_id)

private theorem small_with_support [LocallySmall.{w} D] (value : D → X → A) (U : Set A)
    [Small.{w} {F : D // ∀ j, value F j ∈ U}] :
    Small.{w} {p : FiniteFan D outward // p.support value ⊆ U} := by
  let E := {F : D // ∀ j, value F j ∈ U}
  let Code := Σ n : ℕ, Σ c : E, Σ d : Fin n → E, ∀ j : Fin n,
    (if outward then c.val else (d j).val) ⟶ (if outward then (d j).val else c.val)
  let encode (p : {p : FiniteFan D outward // p.support value ⊆ U}) : Code :=
    let hp := (p.val.support_subset_iff value U).mp p.property
    ⟨p.val.n, ⟨p.val.center, hp.1⟩, fun j ↦ ⟨p.val.branch j, hp.2 j⟩, p.val.leg⟩
  let decode (p : Code) : FiniteFan D outward :=
    ⟨p.1, p.2.1.val, fun j ↦ (p.2.2.1 j).val, p.2.2.2⟩
  apply small_of_injective (f := encode)
  intro p q e
  exact Subtype.ext (congrArg decode e)

end FiniteFan

/-- The two model factorizations used in a finite-family closure step. The
field for coproduct families uses the corrected right class from Hub #3278. -/
structure ChunkFactorizations (D : Type b) [Category.{k} D] [ModelCategory D] where
  product : FactorizationData (trivialCofibrations D) (fibrations D)
  coproduct : FactorizationData (cofibrations D) (trivialFibrations D)

namespace ChunkFactorizations

variable {D : Type b} [Category.{k} D] [ModelCategory D]

/-- Forget an ordinary functorial choice to its pointwise factorization data. -/
def ofFunctorial
    (F : FunctorialFactorizationData (trivialCofibrations D) (fibrations D))
    (G : FunctorialFactorizationData (cofibrations D) (trivialFibrations D)) :
    ChunkFactorizations D :=
  ⟨F.factorizationData, G.factorizationData⟩

/-- The middle object of the factorization of the actual product or
coproduct map. -/
def middle (F : ChunkFactorizations D) : ∀ {outward : Bool}, FiniteFan D outward → D
  | true, p => (F.product p.productMap).Z
  | false, p => (F.coproduct p.coproductMap).Z

/-- The two object-closure clauses, for the specified global choices.
The same choices can be restricted to every closed stage. -/
def IsClosed (F : ChunkFactorizations D) (U : ObjectProperty D) : Prop :=
  ∀ (outward : Bool) (p : FiniteFan D outward), U p.center →
    (∀ j, U (p.branch j)) → U (F.middle p)

end ChunkFactorizations

section Step

variable {D : Type b} [Category.{k} D] [ModelCategory D] {X : Type x}
  (F : ChunkFactorizations D) (E : D → X → A)

/-- The objects contributed by the chosen factorizations of all finite
families supported in a stage. -/
def chunkOutputs (U : Set A) : Set A :=
  ⋃ (outward : Bool) (p : { p : FiniteFan D outward // p.support E ⊆ U }),
    Set.range (fun j ↦ E (F.middle p.val) j)

private theorem chunkOutputs_monotone : Monotone (chunkOutputs F E) := by
  intro U V hUV Y hY
  obtain ⟨outward, hY⟩ := Set.mem_iUnion.mp hY
  obtain ⟨p, hY⟩ := Set.mem_iUnion.mp hY
  exact Set.mem_iUnion.mpr ⟨outward, Set.mem_iUnion.mpr ⟨⟨p.val, p.property.trans hUV⟩, hY⟩⟩

private theorem small_chunkOutputs [Small.{w} X] [LocallySmall.{w} D] (U : Set A)
    [Small.{w} {F : D // ∀ j, E F j ∈ U}] :
    Small.{w} (chunkOutputs F E U) := by
  let (outward : Bool) : Small.{w} { p : FiniteFan D outward // p.support E ⊆ U } :=
    FiniteFan.small_with_support E U
  unfold chunkOutputs
  infer_instance

private theorem chunkOutputs_support {κ : Cardinal.{w}} (hκ : HasCardinalLT (Option ℕ × X) κ)
    {U : Set A} {Y : A} (h : Y ∈ chunkOutputs F E U) :
    ∃ T : Set A, T ⊆ U ∧ HasCardinalLT T κ ∧ Y ∈ chunkOutputs F E T := by
  obtain ⟨outward, h⟩ := Set.mem_iUnion.mp h
  obtain ⟨p, h⟩ := Set.mem_iUnion.mp h
  exact ⟨p.val.support E, p.property, p.val.hasCardinalLT_support E hκ,
    Set.mem_iUnion.mpr ⟨outward, Set.mem_iUnion.mpr ⟨⟨p.val, Set.Subset.rfl⟩, h⟩⟩⟩

private theorem isClosed_of_chunkOutputs_subset {U : Set A}
    (h : chunkOutputs F E U ⊆ U) :
    F.IsClosed (fun G ↦ ∀ j, E G j ∈ U) := by
  intro outward p hc hb j
  have hp : p.support E ⊆ U := (p.support_subset_iff E U).2 ⟨hc, hb⟩
  exact h (Set.mem_iUnion.mpr ⟨outward, Set.mem_iUnion.mpr ⟨⟨p, hp⟩, ⟨j, rfl⟩⟩⟩)

variable [Category.{h} A] [ModelCategory A] {H : Type*} [Category* H] (L : A ⥤ H)

/-- The objects whose images in the homotopy category are in the essential
image of the full seed. -/
def essentialImageObjects (U : ObjectProperty A) : Set A :=
  {Y | (U.ι ⋙ L).essImage (L.obj Y)}

private theorem chunkOutputs_subset_essentialImageObjects
    (E : X → D ⥤ A) (hE : ∀ j, weakEquivalences D ≤ (weakEquivalences A).inverseImage (E j))
    (hL : (weakEquivalences A).IsInvertedBy L) (U : ObjectProperty A) :
    chunkOutputs F (fun G j ↦ (E j).obj G) (essentialImageObjects L U) ⊆
      essentialImageObjects L U := by
  intro Y hY
  obtain ⟨outward, hY⟩ := Set.mem_iUnion.mp hY
  obtain ⟨p, hY⟩ := Set.mem_iUnion.mp hY
  obtain ⟨j, rfl⟩ := hY
  have ⟨u, ⟨e⟩⟩ := p.property (p.val.center_mem_support _ j)
  cases outward with
  | false =>
    let d := F.coproduct p.val.coproductMap
    let : IsIso (L.map ((E j).map d.p)) := hL _ (hE j d.p d.hp.2)
    exact ⟨u, ⟨e ≪≫ (asIso (L.map ((E j).map d.p))).symm⟩⟩
  | true =>
    let d := F.product p.val.productMap
    let f : L.obj ((E j).obj p.val.center) ⟶ L.obj ((E j).obj d.Z) :=
      L.map ((E j).map d.i)
    have hf : IsIso f := hL _ (hE j d.i d.hi.2)
    exact ⟨u, ⟨e ≪≫ @asIso _ _ _ _ f hf⟩⟩

end Step

section Simultaneous

variable [Category.{h} A] [ModelCategory A] [EnrichedOrdinaryCategory SSet.{s} A]
  {ι : Type i} (C : ι → SmallSimplicialCategory.{s})
  {T : ι → EnrichedTensors SSet.{s} A} (M : ∀ t, ProjectiveModel (C t) (T t))

local notation "D" t => EnrichedFunctorCategory SSet (C t) A

/-- The unit test uses the ambient category itself, with evaluation the identity.
At every other test the operation takes the values of the middle strict diagram. -/
def simultaneousChunkStep (F₀ : ChunkFactorizations A)
    (F : ∀ t, let := (M t).model; ChunkFactorizations (D t))
    (U : Set A) : Set A :=
  U ∪ chunkOutputs F₀ (fun (Y : A) (_ : Unit) ↦ Y) U ∪
    ⋃ t, let := (M t).model
         chunkOutputs (F t) (fun G j ↦ G.toEnrichedFunctor.obj j) U

/-- Enlarging the input stage preserves all of its operations. -/
theorem simultaneousChunkStep_monotone (F₀ : ChunkFactorizations A)
    (F : ∀ t, let := (M t).model; ChunkFactorizations (D t)) :
    Monotone (simultaneousChunkStep C M F₀ F) := by
  intro U V hUV
  refine Set.union_subset_union (Set.union_subset_union hUV (chunkOutputs_monotone F₀ _ hUV)) ?_
  exact Set.iUnion_mono (fun t ↦ by
    let := (M t).model
    exact chunkOutputs_monotone (F t) _ hUV)

variable [Small.{w} ι] [∀ t, Small.{w} (C t : Type s)]
  [LocallySmall.{w} A] [LocallySmall.{w} SSet.{s}]

/-- A successor of a small stage is small in the same universe. -/
theorem small_simultaneousChunkStep (F₀ : ChunkFactorizations A)
    (F : ∀ t, let := (M t).model; ChunkFactorizations (D t))
    (U : Set A) [Small.{w} U] :
    Small.{w} (simultaneousChunkStep C M F₀ F U) := by
  have : Small.{w} {Y : A // ∀ _ : Unit, Y ∈ U} :=
    small_of_injective (f := fun Y ↦ (⟨Y.val, Y.property ()⟩ : U))
      (fun _ _ h ↦ Subtype.ext (congrArg (fun x : U ↦ x.val) h))
  have : Small.{w} (chunkOutputs F₀ (fun (Y : A) (_ : Unit) ↦ Y) U) := by
    apply small_chunkOutputs
  have (t : ι) : Small.{w}
      (let := (M t).model; chunkOutputs (F t) (fun G j ↦ G.toEnrichedFunctor.obj j) U) := by
    let := (M t).model
    let : LocallySmall.{w} (D t) :=
      ⟨fun G H ↦ small_of_injective (f := fun f : G ⟶ H ↦ fun j : C t ↦ component f j)
        (fun _ _ h ↦ ordinaryComponent_ext (congrFun h))⟩
    let P : ObjectProperty A := fun Y ↦ Y ∈ U
    let : ObjectProperty.Small.{w} P := show Small.{w} U from inferInstance
    have : Small.{w} {G : D t // ∀ j, G.toEnrichedFunctor.obj j ∈ U} :=
      smallStrictDiagramsWithValues (V := SSet.{s}) (C := C t) P
    exact small_chunkOutputs (F t) (fun G j ↦ G.toEnrichedFunctor.obj j) U
  unfold simultaneousChunkStep
  infer_instance

omit [Small.{w} ι] [∀ t, Small.{w} (C t : Type s)]
  [LocallySmall.{w} A] [LocallySmall.{w} SSet.{s}] in
/-- Each output is already enabled by the bounded support of its finite family. -/
theorem simultaneousChunkStep_support (F₀ : ChunkFactorizations A)
    (F : ∀ t, let := (M t).model; ChunkFactorizations (D t)) {κ : Cardinal.{w}}
    (hUnit : HasCardinalLT (Option ℕ × Unit) κ)
    (hC : ∀ t, HasCardinalLT (Option ℕ × C t) κ)
    (U : Set A) (Y : A) (h : Y ∈ simultaneousChunkStep C M F₀ F U) :
    ∃ B : Set A, B ⊆ U ∧ HasCardinalLT B κ ∧ Y ∈ simultaneousChunkStep C M F₀ F B := by
  have hκ : Cardinal.aleph0 ≤ κ := le_of_lt (by
    simpa [hasCardinalLT_iff_cardinal_mk_lt, HasCardinalLT] using
      hUnit.of_injective (fun n : ℕ ↦ (some n, ())) (fun _ _ h ↦ Option.some.inj (congrArg Prod.fst h)))
  rcases h with (h | h) | h
  · refine ⟨{Y}, Set.singleton_subset_iff.mpr h, ?_, Or.inl (Or.inl rfl)⟩
    exact (hasCardinalLT_of_finite _ _ hκ)
  · obtain ⟨B, hBU, hB, hY⟩ := chunkOutputs_support F₀ _ hUnit h
    exact ⟨B, hBU, hB, Or.inl (Or.inr hY)⟩
  · obtain ⟨t, hY⟩ := Set.mem_iUnion.mp h
    let := (M t).model
    obtain ⟨B, hBU, hB, hY⟩ := chunkOutputs_support (F t) _ (hC t) hY
    exact ⟨B, hBU, hB, Or.inr (Set.mem_iUnion.mpr ⟨t, hY⟩)⟩

/-- Simultaneous small closure of the unit test and all the supplied actual
projective diagram categories under the chosen factorizations. The essential
images are computed in the original localization of the ambient model category. -/
theorem exists_small_simultaneous_factorization_closed
    (F₀ : ChunkFactorizations A)
    (F : ∀ t, let := (M t).model; ChunkFactorizations (D t))
    (U : ObjectProperty A) [ObjectProperty.Small.{w} U] :
    ∃ V : ObjectProperty A, U ≤ V ∧ ObjectProperty.Small.{w} V ∧
      F₀.IsClosed V ∧
      (∀ t, let := (M t).model
            (F t).IsClosed (fun G ↦ ∀ j, V (G.toEnrichedFunctor.obj j))) ∧
      (V.ι ⋙ (weakEquivalences A).Q).essImage = (U.ι ⋙ (weakEquivalences A).Q).essImage := by
  let L := (weakEquivalences A).Q
  let W := essentialImageObjects L U
  have hL : (weakEquivalences A).IsInvertedBy L := Localization.inverts L _
  have hU : (Set.ofPred U) ⊆ W := fun Y hY ↦ ⟨⟨Y, hY⟩, ⟨Iso.refl _⟩⟩
  have hW : simultaneousChunkStep C M F₀ F W ⊆ W := by
    intro Y hY
    rcases hY with (hY | hY) | hY
    · exact hY
    · exact chunkOutputs_subset_essentialImageObjects F₀ L (fun _ : Unit ↦ 𝟭 A)
        (fun _ _ _ _ hf ↦ hf) hL U hY
    · obtain ⟨t, hY⟩ := Set.mem_iUnion.mp hY
      let := (M t).model
      exact chunkOutputs_subset_essentialImageObjects (F t) L (fun j ↦ evaluation j)
        (fun j _ _ f hf ↦ by
          rw [(M t).weakEquivalences_eq] at hf
          exact hf j) hL U hY
  obtain ⟨κ, hκ, hbound⟩ := HasCardinalLT.exists_regular_cardinal.{w}
    (Option ℕ × (Unit ⊕ Σ t, C t))
  let : Fact κ.IsRegular := ⟨hκ⟩
  have hUnit := hbound.of_injective (fun x : Option ℕ × Unit ↦ (x.1, Sum.inl x.2))
    (Function.Injective.prodMap Function.injective_id Sum.inl_injective)
  have hC (t : ι) := hbound.of_injective
    (fun x : Option ℕ × C t ↦ (x.1, Sum.inr ⟨t, x.2⟩))
    (fun _ _ h ↦ Prod.ext (congrArg (fun z : Option ℕ × (Unit ⊕ Σ t, C t) ↦ z.1) h)
      (sigma_mk_injective (β := fun t : ι ↦ (C t : Type s))
        (Sum.inr.inj (congrArg (fun z : Option ℕ × (Unit ⊕ Σ t, C t) ↦ z.2) h))))
  let step := simultaneousChunkStep C M F₀ F
  obtain ⟨V, hUV, hVW, hV, hclosed⟩ := exists_small_closed_under_bounded_support step
    (simultaneousChunkStep_monotone C M F₀ F) (fun _ _ h ↦ Or.inl (Or.inl h))
    (fun B h ↦ letI := h; small_simultaneousChunkStep C M F₀ F B)
    (simultaneousChunkStep_support C M F₀ F hUnit hC) hU hW
  refine ⟨(fun Y ↦ Y ∈ V), hUV, hV, ?_, ?_, ?_⟩
  · intro outward p hc hb
    have h := isClosed_of_chunkOutputs_subset F₀ (fun (Y : A) (_ : Unit) ↦ Y)
      (fun _ h ↦ hclosed (Or.inl (Or.inr h)))
    exact h outward p (fun _ ↦ hc) (fun l _ ↦ hb l) ()
  · intro t
    let := (M t).model
    exact isClosed_of_chunkOutputs_subset (F t) (fun G j ↦ G.toEnrichedFunctor.obj j)
      (fun _ h ↦ hclosed (Or.inr (Set.mem_iUnion.mpr ⟨t, h⟩)))
  · ext Y
    constructor
    · rintro ⟨v, ⟨e⟩⟩
      obtain ⟨u, ⟨g⟩⟩ := hVW v.property
      exact ⟨u, ⟨g ≪≫ e⟩⟩
    · rintro ⟨u, ⟨e⟩⟩
      exact ⟨⟨u.obj, hUV u.property⟩, ⟨e⟩⟩

end Simultaneous

section Combinatorial

variable [Category.{h} A] [ModelCategory A] [EnrichedOrdinaryCategory SSet.{s} A]
  [IsLocallyPresentable.{s} A]

/-- A small generating family for the right class gives an ordinary functorial factorization. -/
theorem nonempty_functorialFactorizationOfGenerators
    {D : Type b} [Category.{k} D] [IsLocallyPresentable.{s} D]
    (K : MorphismProperty D) [IsSmall.{s} K] {W₁ W₂ : MorphismProperty D}
    [IsWeakFactorizationSystem W₁ W₂] (hK : K.rlp = W₂) :
    Nonempty (FunctorialFactorizationData W₁ W₂) := by
  let := hasFunctorialFactorization_smallObject K
  refine ⟨(functorialFactorizationData (weakSaturation.{s} K) K.rlp).ofLE ?_ hK.le⟩
  rw [← llp_eq_of_wfs W₁ W₂, ← hK]
  exact weakSaturation_le_llp_rlp K

/-- The ordinary functorial factorizations of the ambient combinatorial model
category. These use the same generating classes as the projective models. -/
def ChunkFactorizations.ofGenerators (I J : MorphismProperty A)
    [IsSmall.{s} I] [IsSmall.{s} J] (hI : I.rlp = trivialFibrations A)
    (hJ : J.rlp = fibrations A) : ChunkFactorizations A :=
  .ofFunctorial (nonempty_functorialFactorizationOfGenerators J hJ).some
    (nonempty_functorialFactorizationOfGenerators I hI).some

variable (C : SmallSimplicialCategory.{s}) {T : EnrichedTensors SSet.{s} A}
  (R : EnrichedCotensors SSet.{s} A)

local notation "D" => EnrichedFunctorCategory SSet C A

/-- Instantiate both factorizations in the actual enriched functor category.
The generating maps are the free evaluations of the ambient generators. -/
def ProjectiveModel.chunkFactorizations (M : ProjectiveModel C T)
    (I J : MorphismProperty A) [IsSmall.{s} I] [IsSmall.{s} J]
    (hI : I.rlp = trivialFibrations A) (hJ : J.rlp = fibrations A) :
    let := M.model
    ChunkFactorizations D := by
  let := M.model
  let : IsLocallyPresentable.{s} D := EnrichedFunctorCategory.isLocallyPresentable C T R
  let K := evaluationGenerators (fun x : C ↦ T.freeEvaluation x) I
  let F := evaluationGenerators (fun x : C ↦ T.freeEvaluation x) J
  have hK : K.rlp = trivialFibrations D := by
    rw [evaluationGenerators_rlp _ (fun x ↦ T.freeEvaluationAdjunction x), hI]
    change componentwise (fibrations A ⊓ weakEquivalences A) = fibrations D ⊓ weakEquivalences D
    rw [M.fibrations_eq, M.weakEquivalences_eq, componentwise_inf]
  have hF : F.rlp = fibrations D := by
    rw [evaluationGenerators_rlp _ (fun x ↦ T.freeEvaluationAdjunction x), hJ, M.fibrations_eq]
  exact .ofFunctorial (nonempty_functorialFactorizationOfGenerators F hF).some
    (nonempty_functorialFactorizationOfGenerators K hK).some

end Combinatorial

/-- Simultaneous closure using the original projective model on each test and
the ordinary functorial small object argument on its two generating families. -/
theorem exists_small_simultaneous_projective_factorization_closed
    [Category.{h} A] [ModelCategory A] [EnrichedOrdinaryCategory SSet.{s} A]
    [IsLocallyPresentable.{s} A] [LocallySmall.{w} A] [LocallySmall.{w} SSet.{s}]
    {ι : Type i} [Small.{w} ι] (C : ι → SmallSimplicialCategory.{s})
    [∀ t, Small.{w} (C t : Type s)]
    (T : EnrichedTensors SSet.{s} A) (R : EnrichedCotensors SSet.{s} A)
    (hT : let := kanQuillenModelCategory.{s}; T.IsModelCompatible)
    (I J : MorphismProperty A) [IsSmall.{s} I] [IsSmall.{s} J]
    (hI : I.rlp = trivialFibrations A) (hJ : J.rlp = fibrations A)
    (U : ObjectProperty A) [ObjectProperty.Small.{w} U] :
    let M := fun t ↦ projectiveModel (C t) T R hT I J hI hJ
    let F₀ := ChunkFactorizations.ofGenerators I J hI hJ
    let F := fun t ↦ (M t).chunkFactorizations (C t) R I J hI hJ
    ∃ V : ObjectProperty A, U ≤ V ∧ ObjectProperty.Small.{w} V ∧ F₀.IsClosed V ∧
      (∀ t, let := (M t).model
            (F t).IsClosed (fun G ↦ ∀ j, V (G.toEnrichedFunctor.obj j))) ∧
      (V.ι ⋙ (weakEquivalences A).Q).essImage = (U.ι ⋙ (weakEquivalences A).Q).essImage := by
  dsimp only
  apply exists_small_simultaneous_factorization_closed

end

end HigherToposTheory.StrictSimplicialDiagrams
