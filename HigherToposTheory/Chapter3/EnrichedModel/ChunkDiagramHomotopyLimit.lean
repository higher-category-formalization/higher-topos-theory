module

public import HigherToposTheory.Chapter3.EnrichedModel.CofibrantChunkEvaluation
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedRestriction
public import HigherToposTheory.Chapter3.EnrichedModel.CartesianMultiplication
public import HigherToposTheory.Chapter3.EnrichedModel.FibrantChunkLocalization
public import HigherToposTheory.Chapter4.WeakExponentialLimit.CombinatorialTransfer
public import HigherToposTheory.Chapter1.WeakExponentialInvariance

/-!
# Localized diagram categories of a chunk form a homotopy limit

[HTT Proposition A.3.6.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=921), April 9,
2017, printed pp. 903–905.

Let `S` be an excellent model category whose monoidal structure is the Cartesian product, `A` a
combinatorial `S`-enriched model category, `A' = A'₀ ∪ {∞}` a partially ordered set with a
largest element, and `{C_a}` a diagram of small `S`-enriched categories indexed by `A'`. Let
`U ⊆ A` be a chunk. For `a ∈ A'` let `U_f^{C_a}` be the full subcategory of `U^{C_a} ⊆ A^{C_a}`
on the projectively fibrant diagrams and `W_a` its weak equivalences. Assume

* (a) every `C_a` is cofibrant and `U` is a `C_a`-chunk;
* (b) the diagram `{C_a}` exhibits `C_∞` as a homotopy colimit of `{C_a}_{a ∈ A'₀}`;
* (c) the chunk `U` is small.

Then `{U_f^{C_a}[W_a⁻¹]}` exhibits `U_f^{C_∞}[W_∞⁻¹]` as a homotopy limit of its restriction to
`A'₀` (`IsExcellentModelCategory.isHomotopyLimit_chunkLocalizationDiagram`).

## Construction

* `chunkLocalizationDiagram`: `a ↦ U_f^{C_a}[W_a⁻¹]`, contravariant through restriction of diagrams
  along `C_b → C_a` (`chunkRestriction`, from `DiagramCurrying.enrichedRestriction`).
* `chunkModelDiagram`: the input of Proposition A.3.6.15. Its spans are
  `U_f^{C_a}[W_a⁻¹] × C_b ← P(a, b) → U_f[W⁻¹]` with `P(a, b) = (U_f^{C_a} × C_b)[V_{a,b}⁻¹]`, where
  `V_{a,b}` consists of the morphisms `e × id_c`, and the evaluation `(F, c) ↦ F(c)`.

## Proof

As printed, the hypotheses of Proposition A.3.6.15 (`WeakExponentialLimit.isHomotopyLimit_zCone`)
are verified: (i) by Lemma A.3.5.14
(`IsExcellentModelCategory.presentsHomotopyProduct_tensorLocalization`), (iii) by Theorem
A.3.5.15 (`IsExcellentModelCategory.multiplicationPreservesHomotopyColimitsForAll`), (iv) by (b).
For (ii), the diagonal span `σ(a, a)` is weakly equivalent, through Lemma A.3.6.17 and Lemma
A.3.5.14, to the span `(U^{C_a})° ← C_a ⊗ (U^{C_a})° → U°` given by the evaluation. The printed
proof quotes Corollary A.3.4.14, which is refuted as printed (Hub issue 3400); the case used
here, a cofibrant `C_a` and a small `C_a`-chunk `U`, is
`EvaluationMap.bijective_compChunkEvaluation`, and it shows that this span exhibits a weak
exponential (`isExponentialSpan_chunkEvaluation`).
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
  MorphismProperty Opposite
open HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.WeakExponentialLimit

universe w u a

namespace HigherToposTheory.EnrichedModel

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] enrichedCategory

open EnrichedChunk DiagramCurrying EvaluationMap
open scoped EnrichedChunk

/-! ### Diagrams of localizations -/

section LocalizationDiagram

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [HasPushouts (EnrichedCat.{w,u,w} V)]
  {E : EnrichedCat.{w,u,w} V} (i : walkingArrow (𝟙_ V) ⟶ E)
  {J : Type*} [Category J] (R : J ⥤ EnrichedCat.{w,u,w} V) (ι : J → Type w)
  (ψ : ∀ j, ι j → (walkingArrow (𝟙_ V) ⟶ R.obj j))
  (m : ∀ {j k : J}, (j ⟶ k) → ι j → ι k)
  (hm : ∀ {j k : J} (f : j ⟶ k) (x : ι j), ψ k (m f x) = ψ j x ≫ R.map f)
  (m_id : ∀ (j : J) (x : ι j), m (𝟙 j) x = x)
  (m_comp : ∀ {j k l : J} (f : j ⟶ k) (g : k ⟶ l) (x : ι j), m (f ≫ g) x = m g (m f x))

/-- The functor `C_j[W_j⁻¹] ⟶ C_k[W_k⁻¹]` induced by `R(f) : C_j ⟶ C_k`, when `R(f)` carries
the family `W_j` into the family `W_k` (by the map of index sets `m f`). -/
def localizationDiagramMap {j k : J} (f : j ⟶ k) :
    enrichedLocalization i (ψ j) ⟶ enrichedLocalization i (ψ k) :=
  enrichedLocalizationDesc (R.map f ≫ toEnrichedLocalization i (ψ k))
    (fun x ↦ enrichedLocalizationCell i (ψ k) (m f x)) (fun x ↦ by
      rw [enrichedLocalizationCell_condition, hm, Category.assoc])

@[reassoc (attr := simp)]
theorem toEnrichedLocalization_localizationDiagramMap {j k : J} (f : j ⟶ k) :
    toEnrichedLocalization i (ψ j) ≫ localizationDiagramMap i R ι ψ m hm f =
      R.map f ≫ toEnrichedLocalization i (ψ k) :=
  toEnrichedLocalization_desc _ _ _

@[reassoc (attr := simp)]
theorem enrichedLocalizationCell_localizationDiagramMap {j k : J} (f : j ⟶ k) (x : ι j) :
    enrichedLocalizationCell i (ψ j) x ≫ localizationDiagramMap i R ι ψ m hm f =
      enrichedLocalizationCell i (ψ k) (m f x) :=
  enrichedLocalizationCell_desc _ _ _ _

/-- The diagram `j ↦ C_j[W_j⁻¹]` of localizations (HTT Notation A.3.5.1) of a diagram
`j ↦ C_j` of `S`-enriched categories with compatible families of morphisms `W_j`. -/
def localizationDiagram : J ⥤ EnrichedCat.{w,u,w} V where
  obj j := enrichedLocalization i (ψ j)
  map f := localizationDiagramMap i R ι ψ m hm f
  map_id j := enrichedLocalization_hom_ext
    (by rw [toEnrichedLocalization_localizationDiagramMap, R.map_id, Category.id_comp,
      Category.comp_id])
    (fun x ↦ by rw [enrichedLocalizationCell_localizationDiagramMap, m_id, Category.comp_id])
  map_comp f g := enrichedLocalization_hom_ext
    (by rw [toEnrichedLocalization_localizationDiagramMap, R.map_comp, Category.assoc,
      toEnrichedLocalization_localizationDiagramMap_assoc,
      toEnrichedLocalization_localizationDiagramMap])
    (fun x ↦ by rw [enrichedLocalizationCell_localizationDiagramMap,
      enrichedLocalizationCell_localizationDiagramMap_assoc,
      enrichedLocalizationCell_localizationDiagramMap, m_comp])

theorem localizationDiagram_obj (j : J) :
    (localizationDiagram i R ι ψ m hm m_id m_comp).obj j = enrichedLocalization i (ψ j) := rfl

@[reassoc (attr := simp)]
theorem toEnrichedLocalization_localizationDiagram_map {j k : J} (f : j ⟶ k) :
    toEnrichedLocalization i (ψ j) ≫ (localizationDiagram i R ι ψ m hm m_id m_comp).map f =
      R.map f ≫ toEnrichedLocalization i (ψ k) :=
  toEnrichedLocalization_localizationDiagramMap i R ι ψ m hm f

@[reassoc (attr := simp)]
theorem enrichedLocalizationCell_localizationDiagram_map {j k : J} (f : j ⟶ k) (x : ι j) :
    enrichedLocalizationCell i (ψ j) x ≫ (localizationDiagram i R ι ψ m hm m_id m_comp).map f =
      enrichedLocalizationCell i (ψ k) (m f x) :=
  enrichedLocalizationCell_localizationDiagramMap i R ι ψ m hm f x

end LocalizationDiagram

/-! ### Slices of tensor products -/

section Slices

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]

/-- The slices `C ⟶ C ⊗ D` are natural in both variables. -/
theorem tensorInl_tensorMap_map {C C' D D' : EnrichedCat.{w,u,w} V} (F : C ⟶ C') (G : D ⟶ D')
    (d : D) : tensorInl d ≫ tensorMap F G = F ≫ tensorInl (G.obj d) := by
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) fun c c' ↦ ?_
  change (((ρ_ _).inv ≫ (𝟙 _ ⊗ₘ eId V d)) ≫ (F.map c c' ⊗ₘ G.map d d)) ≫ 𝟙 _ =
    F.map c c' ≫ (ρ_ _).inv ≫ (𝟙 _ ⊗ₘ eId V (G.obj d))
  rw [Category.comp_id, Category.assoc, tensorHom_comp_tensorHom, Category.id_comp,
    EnrichedFunctor.map_id, rightUnitor_inv_naturality_assoc, ← tensorHom_id,
    tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]

@[reassoc]
theorem tensorMap_comp_tensorMap {C C' C'' D D' D'' : EnrichedCat.{w,u,w} V} (F : C ⟶ C')
    (F' : C' ⟶ C'') (G : D ⟶ D') (G' : D' ⟶ D'') :
    tensorMap F G ≫ tensorMap F' G' = tensorMap (F ≫ F') (G ≫ G') :=
  (EnrichedTensor.map_comp V F G F' G').symm

theorem tensorMap_id_id (C D : EnrichedCat.{w,u,w} V) : tensorMap (𝟙 C) (𝟙 D) = 𝟙 _ :=
  EnrichedTensor.map_id V

end Slices

section Swap

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]

/-- The swap is natural in both factors. -/
@[reassoc]
theorem tensorMap_tensorSwap_map {X X' D D' : EnrichedCat.{w,u,w} V} (F : X ⟶ X') (G : D ⟶ D') :
    tensorMap F G ≫ tensorSwap X' D' = tensorSwap X D ≫ tensorMap G F :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ by
    change ((F.map _ _ ⊗ₘ G.map _ _) ≫ (β_ _ _).hom) ≫ 𝟙 _ = (β_ _ _).hom ≫ (G.map _ _ ⊗ₘ F.map _ _)
    rw [Category.comp_id, BraidedCategory.braiding_naturality]

@[reassoc (attr := simp)]
theorem tensorSwap_tensorSwap (X D : EnrichedCat.{w,u,w} V) :
    tensorSwap X D ≫ tensorSwap D X = 𝟙 _ :=
  tensorSwap_tensorSwapInv X D

/-- The slices `X ⟶ D ⊗ X` are natural in the first variable. -/
@[reassoc]
theorem productSlice_tensorMap {X D D' : EnrichedCat.{w,u,w} V} (G : D ⟶ D') (d : D) :
    productSlice X d ≫ tensorMap G (𝟙 X) = productSlice X (G.obj d) := by
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) fun x x' ↦ ?_
  change (((λ_ _).inv ≫ (eId V d ⊗ₘ 𝟙 _)) ≫ (G.map d d ⊗ₘ 𝟙 _)) ≫ 𝟙 _ =
    (λ_ _).inv ≫ (eId V (G.obj d) ⊗ₘ 𝟙 _)
  rw [Category.comp_id, Category.assoc, tensorHom_comp_tensorHom, EnrichedFunctor.map_id,
    Category.id_comp]

end Swap


section Cartesian

variable {V : Type u} [Category.{w} V] [CartesianMonoidalCategory V] [BraidedCategory V]

@[reassoc (attr := simp)]
theorem tensorInl_tensorFst {C D : EnrichedCat.{w,u,w} V} (d : D) :
    tensorInl d ≫ tensorFst C D = 𝟙 C :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun c c' ↦ by
    change (((ρ_ _).inv ≫ (𝟙 _ ⊗ₘ eId V d)) ≫ fst _ _) ≫ 𝟙 _ = 𝟙 _
    simp

/-- A slice followed by the second projection is constant, so it absorbs precomposition. -/
@[reassoc]
theorem comp_tensorInl_tensorSnd {C C' D : EnrichedCat.{w,u,w} V} (F : C' ⟶ C) (d : D) :
    F ≫ tensorInl d ≫ tensorSnd C D = tensorInl d ≫ tensorSnd C' D :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun c c' ↦ by
    change (F.map c c' ≫ ((ρ_ _).inv ≫ (𝟙 _ ⊗ₘ eId V d)) ≫ snd _ _) ≫ 𝟙 _ =
      ((ρ_ _).inv ≫ (𝟙 _ ⊗ₘ eId V d)) ≫ snd _ _
    simp

theorem tensorInl_tensorSnd_comp {C D D' : EnrichedCat.{w,u,w} V} (d : D) (G : D ⟶ D') :
    tensorInl d ≫ tensorSnd C D ≫ G = tensorInl (G.obj d) ≫ tensorSnd C D' := by
  rw [← tensorMap_snd (𝟙 C) G, ← Category.assoc, tensorInl_tensorMap_map, Category.assoc,
    Category.id_comp]

end Cartesian

section CartesianSwap

variable {V : Type u} [Category.{w} V] [CartesianMonoidalCategory V] [SymmetricCategory V]

/-- The swap exchanges the two projections. -/
@[reassoc (attr := simp)]
theorem tensorSwap_tensorFst (C D : EnrichedCat.{w,u,w} V) :
    tensorSwap C D ≫ tensorFst D C = tensorSnd C D :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ by
    change ((β_ _ _).hom ≫ fst _ _) ≫ 𝟙 _ = snd _ _
    simp

@[reassoc (attr := simp)]
theorem tensorSwap_tensorSnd (C D : EnrichedCat.{w,u,w} V) :
    tensorSwap C D ≫ tensorSnd D C = tensorFst C D :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ by
    change ((β_ _ _).hom ≫ snd _ _) ≫ 𝟙 _ = fst _ _
    simp

end CartesianSwap

/-! ### `C ⊗ -` on `hCat_S` and the projections -/

section HoTensor

variable {S : Type u} [Category.{w} S] [CartesianMonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S] [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S]
  [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal]
  {hS : IsExcellentModelCategory S}

omit [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S] [HasLimitsOfSize.{0, 0} S] in
theorem tensorLeftHom_id {C D : EnrichedCat.{w, u, w} S} :
    tensorLeftHom (hS := hS) (C := C) (𝟙 ((hoFunctor hS).obj D)) = 𝟙 _ := by
  simp [tensorLeftHom]
  rfl

omit [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S] [HasLimitsOfSize.{0, 0} S] in
/-- `C ⊗ -` on `hCat_S` commutes with the two projections of `C ⊗ D`. -/
theorem tensorLeftHom_tensorFst_tensorSnd {C D E : EnrichedCat.{w, u, w} S}
    (f : (hoFunctor hS).obj D ⟶ (hoFunctor hS).obj E) :
    tensorLeftHom (C := C) f ≫ (hoFunctor hS).map (tensorFst C E) =
        (hoFunctor hS).map (tensorFst C D) ∧
      tensorLeftHom (C := C) f ≫ (hoFunctor hS).map (tensorSnd C E) =
        (hoFunctor hS).map (tensorSnd C D) ≫ f := by
  let := hS.enrichedModel
  let P : MorphismProperty (HoEnrichedCat S) := fun X Y f ↦
    tensorLeftHom (hS := hS) (C := C) (D := X.as.obj) (E := Y.as.obj) f ≫
        (hoFunctor hS).map (tensorFst C Y.as.obj) = (hoFunctor hS).map (tensorFst C X.as.obj) ∧
      tensorLeftHom (hS := hS) (C := C) (D := X.as.obj) (E := Y.as.obj) f ≫
        (hoFunctor hS).map (tensorSnd C Y.as.obj) = (hoFunctor hS).map (tensorSnd C X.as.obj) ≫ f
  have : P.IsStableUnderComposition := ⟨fun {X Y Z} f g hf hg ↦ by
    refine ⟨?_, ?_⟩
    · change tensorLeftHom (hS := hS) (C := C) (D := X.as.obj) (E := Z.as.obj) (f ≫ g) ≫ _ = _
      rw [tensorLeftHom_comp, Category.assoc, hg.1, hf.1]
    · change tensorLeftHom (hS := hS) (C := C) (D := X.as.obj) (E := Z.as.obj) (f ≫ g) ≫ _ = _
      rw [tensorLeftHom_comp, Category.assoc, hg.2, ← Category.assoc, hf.2, Category.assoc]⟩
  have hP := Localization.Construction.morphismProperty_eq_top' P
    (fun X Y g ↦ by
      refine ⟨?_, ?_⟩
      · change tensorLeftHom (hS := hS) (C := C) ((hoFunctor hS).map g) ≫ _ = _
        rw [tensorLeftHom_map, ← Functor.map_comp]
        change (hoFunctor hS).map (tensorMap (𝟙 C) g ≫ tensorFst C Y) = _
        rw [tensorMap_fst, Category.comp_id]
        rfl
      · change tensorLeftHom (hS := hS) (C := C) ((hoFunctor hS).map g) ≫ _ = _
        rw [tensorLeftHom_map, ← Functor.map_comp, ← Functor.map_comp]
        change (hoFunctor hS).map (tensorMap (𝟙 C) g ≫ tensorSnd C Y) = _
        rw [tensorMap_snd]
        rfl)
    (fun {X Y} e he ↦ by
      have hid : tensorLeftHom (hS := hS) (C := C) (D := Y.as.obj) (E := X.as.obj) e.inv ≫
          tensorLeftHom (hS := hS) (C := C) (D := X.as.obj) (E := Y.as.obj) e.hom = 𝟙 _ := by
        rw [← tensorLeftHom_comp]
        change tensorLeftHom (hS := hS) (C := C) (D := Y.as.obj) (E := Y.as.obj) (e.inv ≫ e.hom) = _
        rw [e.inv_hom_id]
        exact tensorLeftHom_id
      refine ⟨?_, ?_⟩
      · change tensorLeftHom (hS := hS) (C := C) (D := Y.as.obj) (E := X.as.obj) e.inv ≫ _ = _
        rw [← he.1, ← Category.assoc, hid, Category.id_comp]
      · change tensorLeftHom (hS := hS) (C := C) (D := Y.as.obj) (E := X.as.obj) e.inv ≫ _ = _
        refine (Iso.eq_comp_inv e).2 ?_
        rw [Category.assoc]
        erw [← he.2]
        rw [← Category.assoc, hid, Category.id_comp])
  have : P f := by
    rw [hP]
    trivial
  exact this

end HoTensor

/-! ### Restriction of fibrant diagrams with values in a chunk -/

section Restriction

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S] [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S] [MonoidalClosed S]
  {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]
  (hAe : IsEnrichedModelCategory S A) (U : ObjectProperty A)
  {C C' C'' : EnrichedCat.{w, u, w} S}
  [ModelCategory (EnrichedFunctorCategory S C A)] [ModelCategory (EnrichedFunctorCategory S C' A)]
  [ModelCategory (EnrichedFunctorCategory S C'' A)]

include hAe in
/-- Restricting a projectively fibrant diagram with values in `U` gives a projectively fibrant
diagram with values in `U`. -/
theorem enrichedRestriction_mem_fibrantPart (hP : IsProjectiveModel S C A)
    (hP' : IsProjectiveModel S C' A) (p : C' ⟶ C) (F : EnrichedFunctorCategory S C A)
    (hF : fibrantPart (diagramsIn S C U) F) :
    fibrantPart (diagramsIn S C' U) ((enrichedRestriction A p).obj F) := by
  obtain ⟨T⟩ := hAe.tensored
  have := hF.2
  exact ⟨fun x ↦ hF.1 (p.obj x), isFibrant_of_values T hP'.fibrations_eq _
    (fun x ↦ isFibrant_values T hP.fibrations_eq.le F (p.obj x))⟩

omit [SymmetricCategory S] [HasLimitsOfSize.{w, w} S] [MonoidalClosed S] in
include hAe in
/-- The values of a projectively fibrant diagram with values in `U` are fibrant objects of
`U`. -/
theorem fibrantPart_values (hP : IsProjectiveModel S C A)
    (F : (fibrantPart (diagramsIn S C U)).FullSubcategory) (x : C) :
    fibrantPart U (F.obj.toEnrichedFunctor.obj x) := by
  obtain ⟨T⟩ := hAe.tensored
  have := F.property.2
  exact ⟨F.property.1 x, isFibrant_values T hP.fibrations_eq.le F.obj x⟩

variable [Small.{w} U.FullSubcategory]

/-- Restriction `U_f^C ⟶ U_f^{C'}` of fibrant diagrams with values in `U` along `p : C' ⟶ C`. -/
def chunkRestriction (hP : IsProjectiveModel S C A) (hP' : IsProjectiveModel S C' A)
    (p : C' ⟶ C) : fibrantChunk S (diagramsIn S C U) ⟶ fibrantChunk S (diagramsIn S C' U) :=
  smallMap (restrictFull (enrichedRestriction A p)
    (enrichedRestriction_mem_fibrantPart hAe U hP hP' p))

theorem chunkRestriction_id (hP : IsProjectiveModel S C A) :
    chunkRestriction hAe U hP hP (𝟙 C) = 𝟙 _ := by
  have e : enrichedRestriction A (𝟙 C) = EnrichedFunctor.id S _ := enrichedRestriction_id
  rw [chunkRestriction, restrictFull_congr e _ (fun _ hx ↦ hx), restrictFull_id, smallMap_id]

theorem chunkRestriction_comp (hP : IsProjectiveModel S C A) (hP' : IsProjectiveModel S C' A)
    (hP'' : IsProjectiveModel S C'' A) (q : C'' ⟶ C') (p : C' ⟶ C) :
    chunkRestriction hAe U hP hP' p ≫ chunkRestriction hAe U hP' hP'' q =
      chunkRestriction hAe U hP hP'' (q ≫ p) := by
  rw [chunkRestriction, chunkRestriction, chunkRestriction, smallMap_comp, restrictFull_comp]
  exact congrArg smallMap (restrictFull_congr (enrichedRestriction_comp q p) _ _)

/-- Restriction carries weak equivalences of `U_f^C` to weak equivalences of `U_f^{C'}`. -/
theorem chunkRestriction_weakEquivalence (hP : IsProjectiveModel S C A)
    (hP' : IsProjectiveModel S C' A) (p : C' ⟶ C)
    (x : chunkWeakEquivalences S (diagramsIn S C U)) :
    weakEquivalences _ (smallModelArrow (x.1 ≫ chunkRestriction hAe U hP hP' p)) := by
  refine (mem_transport_comp_iff (weakEquivalences (EnrichedFunctorCategory S C' A))
    (P := fibrantPart (diagramsIn S C' U)) ((equivShrink _).symm_apply_apply _).symm
    ((equivShrink _).symm_apply_apply _).symm
    (x.1.map WalkingArrow.Obj.source WalkingArrow.Obj.target)
    ((restrictFull (enrichedRestriction A p)
      (enrichedRestriction_mem_fibrantPart hAe U hP hP' p)).map
        (originalObject S _ (x.1.obj WalkingArrow.Obj.source))
        (originalObject S _ (x.1.obj WalkingArrow.Obj.target)))).2 ?_
  obtain ⟨φ, hx⟩ := x
  rw [hP.weakEquivalences_eq] at hx
  rw [hP'.weakEquivalences_eq]
  intro c
  have hc := hx (p.obj c)
  rw [smallModelArrow, component_eHomEquiv_symm] at hc
  rw [component_eHomEquiv_symm]
  change weakEquivalences A ((eHomEquiv S).symm
    ((φ.map WalkingArrow.Obj.source WalkingArrow.Obj.target ≫ restrictionMap A p _ _) ≫
      diagramEnrichedHomProjection (p.comp S _) (p.comp S _) c))
  rw [Category.assoc, restrictionMap_projection]
  exact hc

end Restriction

/-! ### Evaluation of fibrant diagrams -/

section Evaluation

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S] [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S] [MonoidalClosed S]
  {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]
  (hAe : IsEnrichedModelCategory S A) (U : ObjectProperty A) [Small.{w} U.FullSubcategory]
  {C C' : EnrichedCat.{w, u, w} S}
  [ModelCategory (EnrichedFunctorCategory S C A)] [ModelCategory (EnrichedFunctorCategory S C' A)]

variable (C) in
/-- The `S`-enriched functor `U_f^C → A^C` underlying the small model. -/
abbrev fibrantDiagrams : EnrichedFunctor S (fibrantChunk S (diagramsIn S C U))
    (EnrichedFunctorCategory S C A) :=
  (toOriginal S _).comp S (fullSubcategoryInclusion S _)

/-- The evaluation `C ⊗ U_f^C → U_f`, `(c, F) ↦ F(c)`. -/
def fibrantEvaluation (hP : IsProjectiveModel S C A) :
    tensorObj C (fibrantChunk S (diagramsIn S C U)) ⟶ fibrantChunk S U :=
  shrinkTarget (C := tensorObj C (fibrantChunk S (diagramsIn S C U)))
    (corestrict (uncurry (fibrantDiagrams U C)) (fibrantPart U)
      (fun X ↦ fibrantPart_values hAe U hP (originalObject S _ X.2) X.1))

omit [SymmetricCategory S] [ModelCategory S] [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S]
  [MonoidalClosed S] in
theorem corestrict_congr {X B : Type*}
    [EnrichedCategory S X] [Category.{w} B] [EnrichedOrdinaryCategory S B]
    {F F' : EnrichedFunctor S X B} (e : F = F') (P : ObjectProperty B) (h : ∀ x, P (F.obj x))
    (h' : ∀ x, P (F'.obj x)) : corestrict F P h = corestrict F' P h' := by
  subst e
  rfl

omit [ModelCategory S] [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S] [MonoidalClosed S] in
theorem tensorMap_eq_comp {C₁ C₂ D₁ D₂ : EnrichedCat.{w, u, w} S} (F : C₁ ⟶ C₂) (G : D₁ ⟶ D₂) :
    tensorMap F G = (EnrichedTensor.map S F (EnrichedFunctor.id S D₁)).comp S
      (EnrichedTensor.map S (EnrichedFunctor.id S C₂) G) :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ by
    change (F.map _ _ ⊗ₘ G.map _ _) ≫ 𝟙 _ = (F.map _ _ ⊗ₘ 𝟙 _) ≫ (𝟙 _ ⊗ₘ G.map _ _)
    rw [Category.comp_id, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]

omit [ModelCategory S] [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S] [MonoidalClosed S] in
theorem tensorMap_left_comp {C₁ C₂ C₃ D : EnrichedCat.{w, u, w} S} (F : C₁ ⟶ C₂) (F' : C₂ ⟶ C₃) :
    (EnrichedTensor.map S F (EnrichedFunctor.id S D)).comp S
        (EnrichedTensor.map S F' (EnrichedFunctor.id S D)) =
      EnrichedTensor.map S (F ≫ F') (EnrichedFunctor.id S D) :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ by
    change ((F.map _ _ ⊗ₘ 𝟙 _) ≫ (F'.map _ _ ⊗ₘ 𝟙 _)) ≫ 𝟙 _ = (F.map _ _ ≫ F'.map _ _) ⊗ₘ 𝟙 _
    rw [Category.comp_id, tensorHom_comp_tensorHom, Category.comp_id]

omit [SymmetricCategory S] [ModelCategory S] [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S]
  [MonoidalClosed S] in
theorem restrictFull_comp_fullSubcategoryInclusion {X Y : Type*} [Category.{w} X]
    [EnrichedOrdinaryCategory S X] [Category.{w} Y] [EnrichedOrdinaryCategory S Y]
    (Φ : EnrichedFunctor S X Y) {P : ObjectProperty X} {Q : ObjectProperty Y}
    (hΦ : ∀ x, P x → Q (Φ.obj x)) :
    (restrictFull Φ hΦ).comp S (fullSubcategoryInclusion S Q) =
      (fullSubcategoryInclusion S P).comp S Φ :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ by
    change (Φ.map _ _ ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ Φ.map _ _
    rw [Category.comp_id, Category.comp_id, Category.id_comp]

/-- Evaluation is dinatural with respect to restriction: for `r : C' ⟶ C` and `φ : B ⟶ C'`,
`(b, F) ↦ (F|_{C'})(φ b)` is `(b, F) ↦ F(r(φ b))`. -/
theorem tensorMap_chunkRestriction_fibrantEvaluation (hP : IsProjectiveModel S C A)
    (hP' : IsProjectiveModel S C' A) (r : C' ⟶ C) {B : EnrichedCat.{w, u, w} S} (φ : B ⟶ C') :
    tensorMap φ (chunkRestriction hAe U hP hP' r) ≫ fibrantEvaluation hAe U hP' =
      tensorMap (φ ≫ r) (𝟙 _) ≫ fibrantEvaluation hAe U hP := by
  rw [fibrantEvaluation, fibrantEvaluation, comp_shrinkTarget, comp_shrinkTarget,
    corestrict_precomp, corestrict_precomp]
  refine congrArg shrinkTarget (corestrict_congr ?_ _ _ _)
  have h₁ : (chunkRestriction hAe U hP hP' r).comp S (fibrantDiagrams U C') =
      (fibrantDiagrams U C).comp S (enrichedRestriction A r) := by
    rw [chunkRestriction, fibrantDiagrams, ← enrichedFunctor_comp_assoc, smallMap_toOriginal,
      enrichedFunctor_comp_assoc, restrictFull_comp_fullSubcategoryInclusion,
      ← enrichedFunctor_comp_assoc]
  rw [tensorMap_eq_comp, enrichedFunctor_comp_assoc, ← uncurry_precomp, h₁,
    uncurry_comp_enrichedRestriction, ← enrichedFunctor_comp_assoc, tensorMap_left_comp]
  rfl

end Evaluation

/-! ### The evaluation on `U°` and on `U_f` -/

section Comparison

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S] [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S]
  [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] [MonoidalClosed S]
  (hS : IsExcellentModelCategory S)
  {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]
  (hA : IsCombinatorialModelCategory.{w} A) (hAe : IsEnrichedModelCategory S A)
  (U : ObjectProperty A) [Small.{w} U.FullSubcategory]
  (C : EnrichedCat.{w, u, w} S) [ModelCategory (EnrichedFunctorCategory S C A)]
  (hP : IsProjectiveModel S C A)

omit [SymmetricCategory S] [ModelCategory S] [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S]
  [HasLimitsOfSize.{0, 0} S] [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] [MonoidalClosed S] [Small.{w} U.FullSubcategory] in
theorem bifibrantToFibrant_comp_fullSubcategoryInclusion :
    (bifibrantToFibrant (S := S) U).comp S (fullSubcategoryInclusion S (fibrantPart U)) =
      fullSubcategoryInclusion S (bifibrantPart U) :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ by
    change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _
    rw [Category.id_comp, Category.id_comp]

omit [SymmetricCategory S] [ModelCategory S] [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S]
  [HasLimitsOfSize.{0, 0} S] [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] [MonoidalClosed S] [Small.{w} U.FullSubcategory] in
theorem corestrict_comp_bifibrantToFibrant {X : Type*} [EnrichedCategory S X]
    (F : EnrichedFunctor S X A) (h : ∀ x, bifibrantPart U (F.obj x)) :
    (corestrict F (bifibrantPart U) h).comp S (bifibrantToFibrant U) =
      corestrict F (fibrantPart U) (fun x ↦ ⟨(h x).1, (h x).2.2⟩) :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ by
    change (F.map _ _ ≫ 𝟙 _) ≫ 𝟙 _ = F.map _ _
    rw [Category.comp_id, Category.comp_id]

omit [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] in
/-- The evaluation `C ⊗ (U^C)° → U°` followed by `U° ⊂ U_f` is the evaluation
`C ⊗ U_f^C → U_f` on `(U^C)° ⊂ U_f^C`. -/
@[reassoc]
theorem tensorMap_bifibrantChunkInclusion_fibrantEvaluation :
    tensorMap (𝟙 C) (bifibrantChunkInclusion S (diagramsIn S C U)) ≫ fibrantEvaluation hAe U hP =
      chunkEvaluation hS hA hAe C hP U ≫ bifibrantChunkInclusion S U := by
  rw [fibrantEvaluation, comp_shrinkTarget, corestrict_precomp, chunkEvaluation, evaluationHom,
    bifibrantChunkInclusion, bifibrantChunkInclusion, shrinkTarget_comp_smallMap, evaluate,
    enrichedFunctor_comp_assoc, corestrict_comp_bifibrantToFibrant, corestrict_precomp]
  refine congrArg shrinkTarget (corestrict_congr ?_ _ _ _)
  have h₁ : (smallMap (bifibrantToFibrant (diagramsIn S C U))).comp S (fibrantDiagrams U C) =
      (toOriginal S _).comp S (fullSubcategoryInclusion S (bifibrantPart (diagramsIn S C U))) := by
    rw [fibrantDiagrams, ← enrichedFunctor_comp_assoc, smallMap_toOriginal,
      enrichedFunctor_comp_assoc, bifibrantToFibrant_comp_fullSubcategoryInclusion]
  rw [show tensorMap (𝟙 C) (smallMap (bifibrantToFibrant (diagramsIn S C U))) =
      EnrichedTensor.map S (EnrichedFunctor.id S C)
        (smallMap (bifibrantToFibrant (diagramsIn S C U)))
      from rfl, ← uncurry_precomp, h₁, uncurry_precomp]

omit [HasLimitsOfSize.{0, 0} S] [(weakEquivalences S).IsMonoidal] in
/-- Evaluating a weak equivalence of `U_f^C` at an object of `C` gives a weak equivalence of
`U_f`. -/
theorem productSlice_fibrantEvaluation_weakEquivalence
    (x : chunkWeakEquivalences S (diagramsIn S C U)) (c : C) :
    weakEquivalences A (smallModelArrow (x.1 ≫ productSlice _ c ≫ fibrantEvaluation hAe U hP)) := by
  rw [fibrantEvaluation, comp_shrinkTarget, comp_shrinkTarget]
  refine (mem_transport_iff (weakEquivalences A) ((equivShrink _).symm_apply_apply _).symm
    ((equivShrink _).symm_apply_apply _).symm _).2 ?_
  obtain ⟨φ, hx⟩ := x
  rw [hP.weakEquivalences_eq] at hx
  have hc := hx c
  rw [smallModelArrow, component_eHomEquiv_symm] at hc
  change weakEquivalences A ((eHomEquiv S).symm (φ.map WalkingArrow.Obj.source
    WalkingArrow.Obj.target ≫ (EnrichedTensor.inr S c).map _ _ ≫
      uncurryMap (fibrantDiagrams U C) ⟨c, _⟩ ⟨c, _⟩))
  rw [inr_map_uncurryMap]
  change weakEquivalences A ((eHomEquiv S).symm (φ.map WalkingArrow.Obj.source
    WalkingArrow.Obj.target ≫ (𝟙 _ ≫ 𝟙 _) ≫ diagramEnrichedHomProjection _ _ c))
  rw [Category.id_comp, Category.id_comp]
  exact hc

end Comparison

/-! ### The evaluation `P(a, b) → U_f[W⁻¹]` -/

section PairEvaluation

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S] [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S]
  [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] [MonoidalClosed S]
  [HasPushouts (EnrichedCat.{w, u, w} S)]
  {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]
  (hAe : IsEnrichedModelCategory S A) (U : ObjectProperty A) [Small.{w} U.FullSubcategory]
  {E : EnrichedCat.{w, u, w} S} (i : walkingArrow (𝟙_ S) ⟶ E)
  {C : EnrichedCat.{w, u, w} S} [ModelCategory (EnrichedFunctorCategory S C A)]
  (hP : IsProjectiveModel S C A) {D : EnrichedCat.{w, u, w} S}

variable (C) in
/-- The weak equivalences `W` of `U_f^C`, as a family of morphisms of `U_f^C`. -/
abbrev chunkFamily : chunkWeakEquivalences S (diagramsIn S C U) →
    (walkingArrow (𝟙_ S) ⟶ fibrantChunk S (diagramsIn S C U)) :=
  fun x ↦ x.1

/-- `U_f[W⁻¹]`, for the weak equivalences `W` of `A` between objects of `U_f`. -/
abbrev chunkTarget : EnrichedCat.{w, u, w} S :=
  enrichedLocalization i (fun x : chunkWeakEquivalences S U ↦ x.1)

/-- The evaluation `U_f^C ⊗ D → U_f`, `(F, d) ↦ F(φ d)`, for `φ : D ⟶ C`. -/
def pairEvaluation (φ : D ⟶ C) : tensorObj (fibrantChunk S (diagramsIn S C U)) D ⟶
    fibrantChunk S U :=
  tensorSwap _ _ ≫ tensorMap φ (𝟙 _) ≫ fibrantEvaluation hAe U hP

omit [HasLimitsOfSize.{0, 0} S] [(weakEquivalences S).IsMonoidal]
  [HasPushouts (EnrichedCat.{w, u, w} S)] in
theorem pairEvaluation_weakEquivalence (φ : D ⟶ C)
    (x : chunkWeakEquivalences S (diagramsIn S C U) × D) :
    weakEquivalences A (smallModelArrow
      (tensorFamily (chunkFamily U C) D x ≫ pairEvaluation hAe U hP φ)) := by
  have h₁ : tensorInl x.2 ≫ tensorSwap (fibrantChunk S (diagramsIn S C U)) D ≫
      tensorMap φ (𝟙 _) ≫ fibrantEvaluation hAe U hP =
      productSlice _ (φ.obj x.2) ≫ fibrantEvaluation hAe U hP := by
    rw [← productSlice_tensorMap_assoc φ x.2, ← tensorInl_tensorSwap, Category.assoc]
  have e : tensorFamily (chunkFamily U C) D x ≫ pairEvaluation hAe U hP φ =
      chunkFamily U C x.1 ≫ productSlice _ (φ.obj x.2) ≫ fibrantEvaluation hAe U hP := by
    rw [tensorFamily, pairEvaluation, Category.assoc, h₁]
  rw [e]
  exact productSlice_fibrantEvaluation_weakEquivalence hAe U C hP x.1 (φ.obj x.2)

/-- The evaluation `P = (U_f^C ⊗ D)[V⁻¹] → U_f[W⁻¹]` induced by `pairEvaluation`, where `V`
consists of the morphisms `e ⊗ id_d` for `e ∈ W`. -/
def localizedPairEvaluation (φ : D ⟶ C) :
    enrichedLocalization i (tensorFamily (chunkFamily U C) D) ⟶ chunkTarget U i :=
  enrichedLocalizationDesc (pairEvaluation hAe U hP φ ≫ toEnrichedLocalization i _)
    (fun x ↦ enrichedLocalizationCell i (fun x : chunkWeakEquivalences S U ↦ x.1)
      ⟨tensorFamily (chunkFamily U C) D x ≫ pairEvaluation hAe U hP φ,
        pairEvaluation_weakEquivalence hAe U hP φ x⟩)
    (fun _ ↦ (enrichedLocalizationCell_condition _ _ _).trans (Category.assoc _ _ _))

omit [HasLimitsOfSize.{0, 0} S] [(weakEquivalences S).IsMonoidal] in
@[reassoc (attr := simp)]
theorem toEnrichedLocalization_localizedPairEvaluation (φ : D ⟶ C) :
    toEnrichedLocalization i (tensorFamily (chunkFamily U C) D) ≫
        localizedPairEvaluation hAe U i hP φ =
      pairEvaluation hAe U hP φ ≫ toEnrichedLocalization i _ :=
  toEnrichedLocalization_desc _ _ _

omit [HasLimitsOfSize.{0, 0} S] [(weakEquivalences S).IsMonoidal] in
theorem enrichedLocalizationCell_localizedPairEvaluation (φ : D ⟶ C)
    (x : chunkWeakEquivalences S (diagramsIn S C U) × D) :
    enrichedLocalizationCell i (tensorFamily (chunkFamily U C) D) x ≫
        localizedPairEvaluation hAe U i hP φ =
      enrichedLocalizationCell i (fun x : chunkWeakEquivalences S U ↦ x.1)
        ⟨tensorFamily (chunkFamily U C) D x ≫ pairEvaluation hAe U hP φ,
          pairEvaluation_weakEquivalence hAe U hP φ x⟩ :=
  enrichedLocalizationCell_desc _ _ _ _

end PairEvaluation

/-! ### Condition (ii): the diagonal spans exhibit weak exponentials -/

section Diagonal

variable {S : Type u} [Category.{w} S] [CartesianMonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S] [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S]
  [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] [MonoidalClosed S]
  (hS : IsExcellentModelCategory S)
  {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]
  (hA : IsCombinatorialModelCategory.{w} A) (hAe : IsEnrichedModelCategory S A)
  (U : ObjectProperty A) [Small.{w} U.FullSubcategory]
  (C : EnrichedCat.{w, u, w} S) [ModelCategory (EnrichedFunctorCategory S C A)]
  (hP : IsProjectiveModel S C A)

/-- **The case of HTT Corollary A.3.4.14 used in Proposition A.3.6.16.** For a cofibrant `C` and
a small `C`-chunk `U`, the evaluation `e : C ⊗ (U^C)° → U°` exhibits `(U^C)°` as a weak
exponential of `U°` by `C` in `hCat_S` (HTT Definition A.3.6.1): `(U^C)° ← C ⊗ (U^C)° → C`
presents a product in `hCat_S`, and for every `D` composition with `e` is a bijection
`Hom(D, (U^C)°) → Hom(C ⊗ D, U°)` (`EvaluationMap.bijective_compChunkEvaluation`). -/
theorem isExponentialSpan_chunkEvaluation (hC : letI := hS.enrichedModel; IsCofibrant C)
    (hU : IsDiagramChunk S C U) :
    letI := hS.enrichedModel
    IsExponentialSpan ((hoFunctor hS).map (tensorSnd C (bifibrantChunk S (diagramsIn S C U))))
      ((hoFunctor hS).map (tensorFst C (bifibrantChunk S (diagramsIn S C U))))
      ((hoFunctor hS).map (chunkEvaluation hS hA hAe C hP U)) := by
  let := hS.enrichedModel
  have hlim (D : EnrichedCat.{w, u, w} S) : IsLimit (BinaryFan.mk
      ((hoFunctor hS).map (tensorSnd C D)) ((hoFunctor hS).map (tensorFst C D))) :=
    BinaryFan.isLimitFlip (hS.presentsHomotopyProduct_tensor C D).some
  refine ⟨hlim _, isExponentialEvaluation_of_cover _ _ fun W ↦ ?_⟩
  let D := (hoFunctor hS).objPreimage W
  refine ⟨(hoFunctor hS).obj D, ((hoFunctor hS).objObjPreimageIso W).symm, _, hlim D, ?_⟩
  have key : exponentialComparison (hlim _) ((hoFunctor hS).map (chunkEvaluation hS hA hAe C hP U))
      (BinaryFan.mk ((hoFunctor hS).map (tensorSnd C D)) ((hoFunctor hS).map (tensorFst C D))) =
      compChunkEvaluation hS hA hAe C hP U D := by
    funext f
    rw [exponentialComparison, compChunkEvaluation]
    congr 1
    obtain ⟨h₁, h₂⟩ := tensorLeftHom_tensorFst_tensorSnd (hS := hS) (C := C) f
    refine BinaryFan.IsLimit.hom_ext (hlim _) ?_ ?_
    · exact ((hlim _).fac _ ⟨WalkingPair.left⟩).trans h₂.symm
    · exact ((hlim _).fac _ ⟨WalkingPair.right⟩).trans h₁.symm
  rw [key]
  exact bijective_compChunkEvaluation hS hA hAe C hP hC U hU D

include hA in
/-- **Condition (ii) in the proof of HTT Proposition A.3.6.16.** For a cofibrant `C` and a small
`C`-chunk `U`, the span `U_f^C[W⁻¹] ← (U_f^C ⊗ C)[V⁻¹] → C` with the evaluation
`(U_f^C ⊗ C)[V⁻¹] → U_f[W⁻¹]` exhibits `U_f^C[W⁻¹]` as a weak exponential of `U_f[W⁻¹]` by `C`.
By Lemma A.3.6.17 and Lemma A.3.5.14 it is weakly equivalent to the span of
`isExponentialSpan_chunkEvaluation`. -/
theorem isExponentialSpan_localizedPairEvaluation
    (hC : letI := hS.enrichedModel; IsCofibrant C) (hU : IsDiagramChunk S C U)
    {E : EnrichedCat.{w, u, w} S} (i : walkingArrow (𝟙_ S) ⟶ E) (e : E ⟶ walkingIsomorphism S)
    (he : i ≫ e = walkingArrowToIsomorphism S)
    (hi : letI := hS.enrichedModel; Cofibration i)
    (hwe : letI := hS.enrichedModel; WeakEquivalence e) (φ : C ⟶ C) (hφ : φ = 𝟙 C) :
    letI := hS.enrichedModel
    IsExponentialSpan
      ((hoFunctor hS).map (tensorLocalizationMap i (chunkFamily U C) C ≫ tensorFst _ C))
      ((hoFunctor hS).map (tensorLocalizationMap i (chunkFamily U C) C ≫ tensorSnd _ C))
      ((hoFunctor hS).map (localizedPairEvaluation hAe U i hP φ)) := by
  subst hφ
  let := hS.enrichedModel
  have hQ : ∀ {X Y : EnrichedCat.{w, u, w} S} (f : X ⟶ Y), WeakEquivalence f →
      IsIso ((hoFunctor hS).map f) := fun f hf ↦ (weakEquivalence_iff_localization_isIso f).1 hf
  have hV := diagram_isCombinatorial hS C hA hAe hP
  have hzV : WeakEquivalence (bifibrantChunkInclusion S (diagramsIn S C U) ≫
      toEnrichedLocalization i (chunkFamily U C)) :=
    hS.weakEquivalence_bifibrantChunk_toFibrantLocalization
      (hV.2.modelTensors hV.2.tensored.some) hU.2 i e he
  have hzU : WeakEquivalence (bifibrantChunkInclusion S U ≫
      toEnrichedLocalization i (fun x : chunkWeakEquivalences S U ↦ x.1)) :=
    hS.weakEquivalence_bifibrantChunk_toFibrantLocalization
      (hAe.modelTensors hAe.tensored.some) hU.1 i e he
  have hloc : WeakEquivalence (tensorLocalizationMap i (chunkFamily U C) C) :=
    weakEquivalence_tensorLocalizationMap hS i e he hi hwe _ C
  have hiP : (tensorSwap C (bifibrantChunk S (diagramsIn S C U)) ≫
      tensorMap (bifibrantChunkInclusion S (diagramsIn S C U)) (𝟙 C) ≫
      toEnrichedLocalization i (tensorFamily (chunkFamily U C) C)) ≫
        tensorLocalizationMap i (chunkFamily U C) C =
      tensorSwap C (bifibrantChunk S (diagramsIn S C U)) ≫
        tensorMap (bifibrantChunkInclusion S (diagramsIn S C U) ≫
          toEnrichedLocalization i (chunkFamily U C)) (𝟙 C) := by
    rw [Category.assoc, Category.assoc, toEnrichedLocalization_tensorLocalizationMap,
      tensorMap_comp_tensorMap, Category.comp_id]
  have hiP' : WeakEquivalence (tensorSwap C (bifibrantChunk S (diagramsIn S C U)) ≫
      tensorMap (bifibrantChunkInclusion S (diagramsIn S C U)) (𝟙 C) ≫
      toEnrichedLocalization i (tensorFamily (chunkFamily U C) C)) := by
    have : WeakEquivalence (tensorMap (bifibrantChunkInclusion S (diagramsIn S C U) ≫
        toEnrichedLocalization i (chunkFamily U C)) (𝟙 C)) :=
      weakEquivalence_enrichedTensorRight_map hS.enrichedModel_weakEquivalences C _
    have : IsIso (tensorSwap C (bifibrantChunk S (diagramsIn S C U))) :=
      ⟨⟨tensorSwap _ _, tensorSwap_tensorSwap _ _, tensorSwap_tensorSwap _ _⟩⟩
    have : WeakEquivalence ((tensorSwap C (bifibrantChunk S (diagramsIn S C U)) ≫
        tensorMap (bifibrantChunkInclusion S (diagramsIn S C U)) (𝟙 C) ≫
        toEnrichedLocalization i (tensorFamily (chunkFamily U C) C)) ≫
          tensorLocalizationMap i (chunkFamily U C) C) := by
      rw [hiP]
      infer_instance
    exact weakEquivalence_of_postcomp _ (tensorLocalizationMap i (chunkFamily U C) C)
  have := hQ _ hiP'
  have := hQ _ hzV
  have := hQ _ hzU
  refine (isExponentialSpan_iff_of_iso
    (asIso ((hoFunctor hS).map (tensorSwap C (bifibrantChunk S (diagramsIn S C U)) ≫
      tensorMap (bifibrantChunkInclusion S (diagramsIn S C U)) (𝟙 C) ≫
      toEnrichedLocalization i (tensorFamily (chunkFamily U C) C))))
    (asIso ((hoFunctor hS).map (bifibrantChunkInclusion S (diagramsIn S C U) ≫
      toEnrichedLocalization i (chunkFamily U C)))) (Iso.refl _)
    (asIso ((hoFunctor hS).map (bifibrantChunkInclusion S U ≫
      toEnrichedLocalization i (fun x : chunkWeakEquivalences S U ↦ x.1))))
    ?_ ?_ ?_).1 (isExponentialSpan_chunkEvaluation hS hA hAe U C hP hC hU)
  · simp only [asIso_hom, ← Functor.map_comp]
    congr 1
    rw [← Category.assoc _ (tensorLocalizationMap i (chunkFamily U C) C), hiP, Category.assoc,
      tensorMap_fst, tensorSwap_tensorFst_assoc]
  · simp only [asIso_hom, Iso.refl_hom, Category.comp_id, ← Functor.map_comp]
    congr 1
    rw [← Category.assoc _ (tensorLocalizationMap i (chunkFamily U C) C), hiP, Category.assoc,
      tensorMap_snd, Category.comp_id, tensorSwap_tensorSnd]
  · simp only [asIso_hom, ← Functor.map_comp]
    congr 1
    rw [Category.assoc, Category.assoc, toEnrichedLocalization_localizedPairEvaluation,
      pairEvaluation, tensorMap_id_id, Category.id_comp]
    simp only [Category.assoc]
    erw [tensorMap_tensorSwap_map_assoc, tensorSwap_tensorSwap_assoc,
      tensorMap_bifibrantChunkInclusion_fibrantEvaluation_assoc]

end Diagonal

/-! ### The input of Proposition A.3.6.15 -/

section ModelDiagram

variable {S : Type u} [Category.{w} S] [CartesianMonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S] [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S]
  [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] [MonoidalClosed S]
  [HasPushouts (EnrichedCat.{w, u, w} S)]
  {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]
  (hAe : IsEnrichedModelCategory S A) (U : ObjectProperty A) [Small.{w} U.FullSubcategory]
  {E : EnrichedCat.{w, u, w} S} (i : walkingArrow (𝟙_ S) ⟶ E)
  {A' : Type w} [PartialOrder A'] (Cd : A' ⥤ EnrichedCat.{w, u, w} S)
  [∀ a, ModelCategory (EnrichedFunctorCategory S (Cd.obj a) A)]
  (hP : ∀ a, IsProjectiveModel S (Cd.obj a) A)

/-- The diagram `a ↦ U_f^{C_a}` of fibrant diagrams with values in `U`, contravariant through
restriction along `C_b → C_a`. -/
def chunkDiagramBase : A'ᵒᵖ ⥤ EnrichedCat.{w, u, w} S where
  obj a := fibrantChunk S (diagramsIn S (Cd.obj a.unop) U)
  map f := chunkRestriction hAe U (hP _) (hP _) (Cd.map f.unop)
  map_id a := by
    rw [unop_id, CategoryTheory.Functor.map_id]
    exact chunkRestriction_id hAe U (hP _)
  map_comp f g := by
    rw [unop_comp, CategoryTheory.Functor.map_comp]
    exact (chunkRestriction_comp hAe U _ _ _ _ _).symm

/-- The index set of the weak equivalences `W_a` of `U_f^{C_a}`. -/
abbrev chunkWeakIndex (a : A'ᵒᵖ) : Type w :=
  chunkWeakEquivalences S (diagramsIn S (Cd.obj a.unop) U)

/-- Restriction carries `W_a` into `W_b`. -/
def chunkWeakIndexMap {a b : A'ᵒᵖ} (f : a ⟶ b) (x : chunkWeakIndex U Cd a) :
    chunkWeakIndex U Cd b :=
  ⟨x.1 ≫ (chunkDiagramBase hAe U Cd hP).map f,
    chunkRestriction_weakEquivalence hAe U (hP _) (hP _) (Cd.map f.unop) x⟩

/-- **The diagram of HTT Proposition A.3.6.16**: `a ↦ U_f^{C_a}[W_a⁻¹]`. -/
def chunkLocalizationDiagram : A'ᵒᵖ ⥤ EnrichedCat.{w, u, w} S :=
  localizationDiagram i (chunkDiagramBase hAe U Cd hP) (chunkWeakIndex U Cd)
    (fun a ↦ chunkFamily U (Cd.obj a.unop)) (chunkWeakIndexMap hAe U Cd hP) (fun _ _ ↦ rfl)
    (fun _ x ↦ Subtype.ext ((congrArg (x.1 ≫ ·) ((chunkDiagramBase hAe U Cd hP).map_id _)).trans
      (Category.comp_id _)))
    (fun f g x ↦ Subtype.ext
      ((congrArg (x.1 ≫ ·) ((chunkDiagramBase hAe U Cd hP).map_comp f g)).trans
      (Category.assoc _ _ _).symm))

omit [HasLimitsOfSize.{0, 0} S] [(weakEquivalences S).IsMonoidal] in
theorem chunkLocalizationDiagram_obj (a : A'ᵒᵖ) :
    (chunkLocalizationDiagram hAe U i Cd hP).obj a =
      enrichedLocalization i (chunkFamily U (Cd.obj a.unop)) := rfl

omit [HasLimitsOfSize.{0, 0} S] [(weakEquivalences S).IsMonoidal] in
@[reassoc]
theorem toEnrichedLocalization_chunkLocalizationDiagram_map {a b : A'ᵒᵖ} (f : a ⟶ b) :
    toEnrichedLocalization i (chunkFamily U (Cd.obj a.unop)) ≫
        (chunkLocalizationDiagram hAe U i Cd hP).map f =
      (chunkDiagramBase hAe U Cd hP).map f ≫
        toEnrichedLocalization i (chunkFamily U (Cd.obj b.unop)) :=
  toEnrichedLocalization_localizationDiagramMap i (chunkDiagramBase hAe U Cd hP)
    (chunkWeakIndex U Cd) (fun a ↦ chunkFamily U (Cd.obj a.unop)) (chunkWeakIndexMap hAe U Cd hP)
    (fun _ _ ↦ rfl) f

omit [HasLimitsOfSize.{0, 0} S] [(weakEquivalences S).IsMonoidal] in
@[reassoc]
theorem enrichedLocalizationCell_chunkLocalizationDiagram_map {a b : A'ᵒᵖ} (f : a ⟶ b)
    (x : chunkWeakIndex U Cd a) :
    enrichedLocalizationCell i (chunkFamily U (Cd.obj a.unop)) x ≫
        (chunkLocalizationDiagram hAe U i Cd hP).map f =
      enrichedLocalizationCell i (chunkFamily U (Cd.obj b.unop))
        (chunkWeakIndexMap hAe U Cd hP f x) :=
  enrichedLocalizationCell_localizationDiagramMap i (chunkDiagramBase hAe U Cd hP)
    (chunkWeakIndex U Cd) (fun a ↦ chunkFamily U (Cd.obj a.unop)) (chunkWeakIndexMap hAe U Cd hP)
    (fun _ _ ↦ rfl) f x

/-- The diagram `(a, b) ↦ U_f^{C_a} ⊗ C_b` on the pairs `b ≤ a`. -/
def chunkPairBase : Index A' ⥤ EnrichedCat.{w, u, w} S where
  obj p := tensorObj ((chunkDiagramBase hAe U Cd hP).obj (first.obj p)) (Cd.obj (second.obj p))
  map f := tensorMap ((chunkDiagramBase hAe U Cd hP).map (first.map f)) (Cd.map (second.map f))
  map_id p := by
    simp only [CategoryTheory.Functor.map_id]
    exact tensorMap_id_id _ _
  map_comp f g := by
    simp only [CategoryTheory.Functor.map_comp]
    exact (tensorMap_comp_tensorMap _ _ _ _).symm

omit [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] [HasPushouts (EnrichedCat.{w, u, w} S)] in
theorem chunkPairBase_map {p q : Index A'} (f : p ⟶ q) :
    (chunkPairBase hAe U Cd hP).map f =
      tensorMap ((chunkDiagramBase hAe U Cd hP).map (first.map f)) (Cd.map (second.map f)) := rfl

/-- The index set of the family `V_{a,b} = W_a × C_b`. -/
abbrev chunkPairIndex (p : Index A') : Type w :=
  chunkWeakIndex U Cd (first.obj p) × Cd.obj (second.obj p)

def chunkPairIndexMap {p q : Index A'} (f : p ⟶ q) (x : chunkPairIndex U Cd p) :
    chunkPairIndex U Cd q :=
  (chunkWeakIndexMap hAe U Cd hP (first.map f) x.1, (Cd.map (second.map f)).obj x.2)

omit [HasLimitsOfSize.{0, 0} S] [(weakEquivalences S).IsMonoidal]
  [HasPushouts (EnrichedCat.{w, u, w} S)] in
theorem chunkPairFamily_map {p q : Index A'} (f : p ⟶ q) (x : chunkPairIndex U Cd p) :
    tensorFamily (chunkFamily U (Cd.obj (first.obj q).unop)) (Cd.obj (second.obj q))
        (chunkPairIndexMap hAe U Cd hP f x) =
      tensorFamily (chunkFamily U (Cd.obj (first.obj p).unop)) (Cd.obj (second.obj p)) x ≫
        (chunkPairBase hAe U Cd hP).map f := by
  change (x.1.1 ≫ _) ≫ tensorInl _ = (x.1.1 ≫ tensorInl x.2) ≫ tensorMap _ _
  rw [Category.assoc, Category.assoc, tensorInl_tensorMap_map]
  rfl

/-- `P(a, b) = (U_f^{C_a} ⊗ C_b)[V_{a,b}⁻¹]`, where `V_{a,b}` consists of the morphisms
`e ⊗ id_c` for `e ∈ W_a` and `c ∈ C_b`. -/
def chunkPairDiagram : Index A' ⥤ EnrichedCat.{w, u, w} S :=
  localizationDiagram i (chunkPairBase hAe U Cd hP) (chunkPairIndex U Cd)
    (fun p ↦ tensorFamily (chunkFamily U (Cd.obj (first.obj p).unop)) (Cd.obj (second.obj p)))
    (chunkPairIndexMap hAe U Cd hP) (chunkPairFamily_map hAe U Cd hP)
    (fun p x ↦ Prod.ext
      (Subtype.ext ((congrArg (x.1.1 ≫ ·) ((chunkDiagramBase hAe U Cd hP).map_id _)).trans
        (Category.comp_id _)))
      (by
        change (Cd.map (second.map (𝟙 p))).obj x.2 = x.2
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
        rfl))
    (fun f g x ↦ Prod.ext
      (Subtype.ext ((congrArg (x.1.1 ≫ ·)
        ((chunkDiagramBase hAe U Cd hP).map_comp (first.map f) (first.map g) ▸
          congrArg (chunkDiagramBase hAe U Cd hP).map (first.map_comp f g))).trans
        (Category.assoc _ _ _).symm))
      (by
        change (Cd.map (second.map (f ≫ g))).obj x.2 =
          (Cd.map (second.map g)).obj ((Cd.map (second.map f)).obj x.2)
        rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
        rfl))

omit [HasLimitsOfSize.{0, 0} S] [(weakEquivalences S).IsMonoidal] in
@[reassoc]
theorem toEnrichedLocalization_chunkPairDiagram_map {p q : Index A'} (f : p ⟶ q) :
    toEnrichedLocalization i
        (tensorFamily (chunkFamily U (Cd.obj (first.obj p).unop)) (Cd.obj (second.obj p))) ≫
        (chunkPairDiagram hAe U i Cd hP).map f =
      (chunkPairBase hAe U Cd hP).map f ≫ toEnrichedLocalization i
        (tensorFamily (chunkFamily U (Cd.obj (first.obj q).unop)) (Cd.obj (second.obj q))) :=
  toEnrichedLocalization_localizationDiagramMap i (chunkPairBase hAe U Cd hP)
    (chunkPairIndex U Cd)
    (fun p ↦ tensorFamily (chunkFamily U (Cd.obj (first.obj p).unop)) (Cd.obj (second.obj p)))
    (chunkPairIndexMap hAe U Cd hP) (chunkPairFamily_map hAe U Cd hP) f

omit [HasLimitsOfSize.{0, 0} S] [(weakEquivalences S).IsMonoidal] in
@[reassoc]
theorem enrichedLocalizationCell_chunkPairDiagram_map {p q : Index A'} (f : p ⟶ q)
    (x : chunkPairIndex U Cd p) :
    enrichedLocalizationCell i
        (tensorFamily (chunkFamily U (Cd.obj (first.obj p).unop)) (Cd.obj (second.obj p))) x ≫
        (chunkPairDiagram hAe U i Cd hP).map f =
      enrichedLocalizationCell i
        (tensorFamily (chunkFamily U (Cd.obj (first.obj q).unop)) (Cd.obj (second.obj q)))
        (chunkPairIndexMap hAe U Cd hP f x) :=
  enrichedLocalizationCell_localizationDiagramMap i (chunkPairBase hAe U Cd hP)
    (chunkPairIndex U Cd)
    (fun p ↦ tensorFamily (chunkFamily U (Cd.obj (first.obj p).unop)) (Cd.obj (second.obj p)))
    (chunkPairIndexMap hAe U Cd hP) (chunkPairFamily_map hAe U Cd hP) f x

/-- The evaluations `P(a, b) → U_f[W⁻¹]`. -/
def chunkPairEvaluation (p : Index A') :
    (chunkPairDiagram hAe U i Cd hP).obj p ⟶ chunkTarget U i :=
  localizedPairEvaluation hAe U i (hP _) (Cd.map (homOfLE p.property))

omit [HasLimitsOfSize.{0, 0} S] [(weakEquivalences S).IsMonoidal] in
theorem toEnrichedLocalization_chunkPairEvaluation (p : Index A') :
    toEnrichedLocalization i
        (tensorFamily (chunkFamily U (Cd.obj (first.obj p).unop)) (Cd.obj (second.obj p))) ≫
        chunkPairEvaluation hAe U i Cd hP p =
      pairEvaluation hAe U (hP _) (Cd.map (homOfLE p.property)) ≫
        toEnrichedLocalization i (fun x : chunkWeakEquivalences S U ↦ x.1) :=
  toEnrichedLocalization_localizedPairEvaluation hAe U i (hP _) _

omit [HasLimitsOfSize.{0, 0} S] [(weakEquivalences S).IsMonoidal] in
theorem enrichedLocalizationCell_chunkPairEvaluation (p : Index A') (x : chunkPairIndex U Cd p) :
    enrichedLocalizationCell i
        (tensorFamily (chunkFamily U (Cd.obj (first.obj p).unop)) (Cd.obj (second.obj p))) x ≫
        chunkPairEvaluation hAe U i Cd hP p =
      enrichedLocalizationCell i (fun x : chunkWeakEquivalences S U ↦ x.1)
        ⟨tensorFamily (chunkFamily U (Cd.obj (first.obj p).unop)) (Cd.obj (second.obj p)) x ≫
          pairEvaluation hAe U (hP _) (Cd.map (homOfLE p.property)),
          pairEvaluation_weakEquivalence hAe U (hP _) _ x⟩ :=
  enrichedLocalizationCell_localizedPairEvaluation hAe U i (hP _) _ x

omit [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] [HasPushouts (EnrichedCat.{w, u, w} S)] in
/-- Evaluation is compatible with the maps of the diagram `P`. -/
@[reassoc]
theorem chunkPairBase_map_pairEvaluation {p q : Index A'} (f : p ⟶ q) :
    (chunkPairBase hAe U Cd hP).map f ≫ pairEvaluation hAe U (hP _) (Cd.map (homOfLE q.property)) =
      pairEvaluation hAe U (hP _) (Cd.map (homOfLE p.property)) := by
  change tensorMap (chunkRestriction hAe U (hP _) (hP _) (Cd.map (first.map f).unop))
      (Cd.map (second.map f)) ≫ tensorSwap _ _ ≫ tensorMap (Cd.map (homOfLE q.property)) (𝟙 _) ≫
      fibrantEvaluation hAe U (hP _) =
    tensorSwap _ _ ≫ tensorMap (Cd.map (homOfLE p.property)) (𝟙 _) ≫
      fibrantEvaluation hAe U (hP _)
  rw [tensorMap_tensorSwap_map_assoc, tensorMap_comp_tensorMap_assoc, Category.comp_id,
    tensorMap_chunkRestriction_fibrantEvaluation, ← Cd.map_comp, ← Cd.map_comp]
  rfl

/-- The projection `P(a, b) → U_f^{C_a}[W_a⁻¹]`. -/
abbrev chunkPairFst (p : Index A') : (chunkPairDiagram hAe U i Cd hP).obj p ⟶
    (chunkLocalizationDiagram hAe U i Cd hP).obj (first.obj p) :=
  tensorLocalizationMap i (chunkFamily U (Cd.obj (first.obj p).unop)) (Cd.obj (second.obj p)) ≫
    tensorFst (enrichedLocalization i (chunkFamily U (Cd.obj (first.obj p).unop)))
      (Cd.obj (second.obj p))

/-- The projection `P(a, b) → C_b`. -/
abbrev chunkPairSnd (p : Index A') :
    (chunkPairDiagram hAe U i Cd hP).obj p ⟶ Cd.obj (second.obj p) :=
  tensorLocalizationMap i (chunkFamily U (Cd.obj (first.obj p).unop)) (Cd.obj (second.obj p)) ≫
    tensorSnd (enrichedLocalization i (chunkFamily U (Cd.obj (first.obj p).unop)))
      (Cd.obj (second.obj p))

omit [HasLimitsOfSize.{0, 0} S] [(weakEquivalences S).IsMonoidal] in
theorem chunkPairFst_naturality {p q : Index A'} (f : p ⟶ q) :
    (chunkPairDiagram hAe U i Cd hP).map f ≫ chunkPairFst hAe U i Cd hP q =
      chunkPairFst hAe U i Cd hP p ≫
        (chunkLocalizationDiagram hAe U i Cd hP).map (first.map f) := by
  refine enrichedLocalization_hom_ext (i := i)
    (ψ := tensorFamily (chunkFamily U (Cd.obj (first.obj p).unop)) (Cd.obj (second.obj p)))
    ?_ (fun x ↦ ?_)
  · erw [toEnrichedLocalization_chunkPairDiagram_map_assoc]
    simp only [chunkPairFst, Category.assoc]
    erw [toEnrichedLocalization_tensorLocalizationMap_assoc,
      toEnrichedLocalization_tensorLocalizationMap_assoc]
    erw [tensorMap_fst_assoc, chunkPairBase_map, tensorMap_comp_tensorMap_assoc, tensorMap_fst,
      toEnrichedLocalization_chunkLocalizationDiagram_map]
    rfl
  · erw [enrichedLocalizationCell_chunkPairDiagram_map_assoc]
    simp only [chunkPairFst, Category.assoc]
    erw [enrichedLocalizationCell_tensorLocalizationMap_assoc,
      enrichedLocalizationCell_tensorLocalizationMap_assoc]
    erw [tensorInl_tensorFst, tensorInl_tensorFst_assoc, Category.comp_id,
      enrichedLocalizationCell_chunkLocalizationDiagram_map]
    rfl

omit [HasLimitsOfSize.{0, 0} S] [(weakEquivalences S).IsMonoidal] in
theorem chunkPairSnd_naturality {p q : Index A'} (f : p ⟶ q) :
    (chunkPairDiagram hAe U i Cd hP).map f ≫ chunkPairSnd hAe U i Cd hP q =
      chunkPairSnd hAe U i Cd hP p ≫ Cd.map (second.map f) := by
  refine enrichedLocalization_hom_ext (i := i)
    (ψ := tensorFamily (chunkFamily U (Cd.obj (first.obj p).unop)) (Cd.obj (second.obj p)))
    ?_ (fun x ↦ ?_)
  · erw [toEnrichedLocalization_chunkPairDiagram_map_assoc]
    simp only [chunkPairSnd, Category.assoc]
    erw [toEnrichedLocalization_tensorLocalizationMap_assoc,
      toEnrichedLocalization_tensorLocalizationMap_assoc]
    erw [tensorMap_snd_assoc, chunkPairBase_map, tensorMap_snd, tensorMap_snd_assoc,
      Category.id_comp, Category.comp_id]
    rfl
  · erw [enrichedLocalizationCell_chunkPairDiagram_map_assoc]
    simp only [chunkPairSnd, Category.assoc]
    erw [enrichedLocalizationCell_tensorLocalizationMap_assoc,
      enrichedLocalizationCell_tensorLocalizationMap_assoc]
    erw [comp_tensorInl_tensorSnd, comp_tensorInl_tensorSnd_assoc, tensorInl_tensorSnd_comp]
    rfl

omit [HasLimitsOfSize.{0, 0} S] [(weakEquivalences S).IsMonoidal] in
theorem chunkPairEvaluation_naturality {p q : Index A'} (f : p ⟶ q) :
    (chunkPairDiagram hAe U i Cd hP).map f ≫ chunkPairEvaluation hAe U i Cd hP q =
      chunkPairEvaluation hAe U i Cd hP p := by
  refine enrichedLocalization_hom_ext (i := i)
    (ψ := tensorFamily (chunkFamily U (Cd.obj (first.obj p).unop)) (Cd.obj (second.obj p)))
    ?_ (fun x ↦ ?_)
  · erw [toEnrichedLocalization_chunkPairDiagram_map_assoc,
      toEnrichedLocalization_chunkPairEvaluation, toEnrichedLocalization_chunkPairEvaluation,
      chunkPairBase_map_pairEvaluation_assoc]
  · erw [enrichedLocalizationCell_chunkPairDiagram_map_assoc,
      enrichedLocalizationCell_chunkPairEvaluation, enrichedLocalizationCell_chunkPairEvaluation]
    have h : tensorFamily (chunkFamily U (Cd.obj (first.obj q).unop)) (Cd.obj (second.obj q))
          (chunkPairIndexMap hAe U Cd hP f x) ≫
          pairEvaluation hAe U (hP _) (Cd.map (homOfLE q.property)) =
        tensorFamily (chunkFamily U (Cd.obj (first.obj p).unop)) (Cd.obj (second.obj p)) x ≫
          pairEvaluation hAe U (hP _) (Cd.map (homOfLE p.property)) := by
      rw [chunkPairFamily_map, Category.assoc, chunkPairBase_map_pairEvaluation]
    exact congrArg (enrichedLocalizationCell i (fun x : chunkWeakEquivalences S U ↦ x.1))
      (Subtype.ext h)

/-- **The input of HTT Proposition A.3.6.15 in the proof of Proposition A.3.6.16**: the spans
`U_f^{C_a}[W_a⁻¹] × C_b ← P(a, b) → U_f[W⁻¹]`. -/
def chunkModelDiagram : ModelDiagram A' (EnrichedCat.{w, u, w} S) where
  X := chunkTarget U i
  Y := Cd
  Z := chunkLocalizationDiagram hAe U i Cd hP
  P := chunkPairDiagram hAe U i Cd hP
  fst :=
    { app := chunkPairFst hAe U i Cd hP
      naturality := fun _ _ f ↦ chunkPairFst_naturality hAe U i Cd hP f }
  snd :=
    { app := chunkPairSnd hAe U i Cd hP
      naturality := fun _ _ f ↦ chunkPairSnd_naturality hAe U i Cd hP f }
  eval :=
    { app := chunkPairEvaluation hAe U i Cd hP
      naturality := fun _ _ f ↦
        (chunkPairEvaluation_naturality hAe U i Cd hP f).trans (Category.comp_id _).symm }

end ModelDiagram

/-! ### HTT Proposition A.3.6.16 -/

section Proposition

variable {S : Type u} [Category.{w} S] [CartesianMonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S] [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S]
  [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] [MonoidalClosed S]
  {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]

/-- **HTT Proposition A.3.6.16.** Let `S` be an excellent model category whose monoidal structure
is the Cartesian product, `A` a combinatorial `S`-enriched model category, `A'` a partially
ordered set with a largest element `⊤` and `{C_a}_{a ∈ A'}` a diagram of small `S`-enriched
categories, each `A^{C_a}` with the projective model structure. Let `U ⊆ A` be a chunk,
`U_f^{C_a} ⊆ U^{C_a}` the projectively fibrant diagrams and `W_a` their weak equivalences.
Assume

* (a) each `C_a` is cofibrant and `U` is a `C_a`-chunk of `A`;
* (b) `{C_a}` exhibits `C_⊤` as a homotopy colimit of `{C_a}_{a ≠ ⊤}`;
* (c) the chunk `U` is small.

Then `{U_f^{C_a}[W_a⁻¹]}` exhibits `U_f^{C_⊤}[W_⊤⁻¹]` as a homotopy limit of
`{U_f^{C_a}[W_a⁻¹]}_{a ≠ ⊤}`. The localizations are those of HTT Notation A.3.5.1, for an
attachment `[1]_S → E → [1]~_S` as in HTT Section A.3.5 (`i` a cofibration, `e` a weak
equivalence). -/
theorem IsExcellentModelCategory.isHomotopyLimit_chunkLocalizationDiagram
    (hS : IsExcellentModelCategory S) (hA : IsCombinatorialModelCategory.{w} A)
    (hAe : IsEnrichedModelCategory S A)
    {A' : Type w} [PartialOrder A'] [OrderTop A'] (Cd : A' ⥤ EnrichedCat.{w, u, w} S)
    [∀ a, ModelCategory (EnrichedFunctorCategory S (Cd.obj a) A)]
    (hP : ∀ a, IsProjectiveModel S (Cd.obj a) A) (U : ObjectProperty A)
    (ha : ∀ a, (letI := hS.enrichedModel; IsCofibrant (Cd.obj a)) ∧ IsDiagramChunk S (Cd.obj a) U)
    (hb : letI := hS.enrichedModel; letI := hS.hasColimitsOfSize_enrichedCat
      IsHomotopyColimit (topCocone Cd))
    [Small.{w} U.FullSubcategory]
    {E : EnrichedCat.{w, u, w} S} (i : walkingArrow (𝟙_ S) ⟶ E) (e : E ⟶ walkingIsomorphism S)
    (he : i ≫ e = walkingArrowToIsomorphism S)
    (hi : letI := hS.enrichedModel; Cofibration i)
    (hwe : letI := hS.enrichedModel; WeakEquivalence e) :
    letI := hS.enrichedModel
    letI := hS.isLocallyPresentable_enrichedCat
    letI : HasLimitsOfSize.{w, w} (EnrichedCat.{w, u, w} S) :=
      hasLimitsOfSize_of_isLocallyPresentable
    IsHomotopyLimit (topCone (chunkLocalizationDiagram hAe U i Cd hP)) := by
  let := hS.enrichedModel
  let := hS.isLocallyPresentable_enrichedCat
  let : HasLimitsOfSize.{w, w} (EnrichedCat.{w, u, w} S) :=
    hasLimitsOfSize_of_isLocallyPresentable
  let := hS.hasColimitsOfSize_enrichedCat
  have hcol : ModelIsHomotopyColimit (chunkModelDiagram hAe U i Cd hP).yCocone := by
    rw [ModelDiagram.yCocone_eq_topCocone]
    exact hb.modelIsHomotopyColimit
  obtain ⟨I, J, hIs, hJs, hI, hJ⟩ := hS.enrichedModel_exists_rlpGenerators
  have h := isHomotopyLimit_zCone hI hJ (chunkModelDiagram hAe U i Cd hP)
    (fun p ↦ hS.presentsHomotopyProduct_tensorLocalization i e he hi hwe _ _)
    (fun a ↦ by
      rw [exhibitsWeakExponential_iff_isExponentialSpan, prod.lift_fst, prod.lift_snd]
      exact isExponentialSpan_localizedPairEvaluation hS hA hAe U (Cd.obj a) (hP a) (ha a).1
        (ha a).2 i e he hi hwe (Cd.map (homOfLE (WeakExponentialLimit.diagonal a).property))
        ((congrArg Cd.map (Subsingleton.elim (α := a ⟶ a) _ (𝟙 a))).trans (Cd.map_id a)))
    hS.multiplicationPreservesHomotopyColimitsForAll hcol
  rw [ModelDiagram.zCone_eq_topCone] at h
  exact h

end Proposition

end

end HigherToposTheory.EnrichedModel
