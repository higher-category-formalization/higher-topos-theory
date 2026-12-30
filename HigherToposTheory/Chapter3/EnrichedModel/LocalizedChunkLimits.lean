module

public import HigherToposTheory.Chapter1.HomotopyLimitFilteredColimits
public import HigherToposTheory.Chapter1.ProjectiveDiagramCofibrationGeneration
public import HigherToposTheory.Chapter3.EnrichedModel.ChunkExhaustion
public import HigherToposTheory.Chapter3.EnrichedModel.CartesianMultiplication
public import HigherToposTheory.Chapter3.EnrichedModel.ChunkDiagramHomotopyLimit
public import HigherToposTheory.Chapter4.WeakExponentialLimit.MappingSpaceReflection

/-!
# HTT Corollary A.3.6.18, below the universe enlargement

[HTT Corollary A.3.6.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=923), April 2017,
printed p. 905. Let `S` be an excellent model category whose monoidal structure is the Cartesian
product, `𝒜` a combinatorial `S`-enriched model category, `A = A₀ ∪ {∞}` a partially ordered set
with a largest element and `{C_a}` a diagram of small `S`-enriched categories which exhibits `C_∞`
as a homotopy colimit of `{C_a}_{a ∈ A₀}`. Then `{𝒜_f^{C_a}[W_a⁻¹]}` exhibits
`𝒜_f^{C_∞}[W_∞⁻¹]` as a homotopy limit of `{𝒜_f^{C_a}[W_a⁻¹]}_{a ∈ A₀}`.

The printed proof has four steps.

1. Without loss of generality each `C_a` is cofibrant. Here: a projectively cofibrant replacement
   `C' ⟶ C` in `Fun(A, Cat_S)` has cofibrant values, is a componentwise weak equivalence and
   satisfies hypothesis (b) exactly when `C` does
   (`exists_cofibrantReplacement_indexDiagram`); homotopy colimit cocones and homotopy limit
   cones at the top are invariant under componentwise weak equivalences
   (`isHomotopyColimit_topCocone_iff`, and `isHomotopyLimit_topCone_iff` on main). Not formalized:
   that the localized diagrams of `C` and of `C'` are componentwise weakly equivalent (in the
   printed proof, Proposition A.3.3.8 and Lemma A.3.6.17 for the large categories `𝒜_f^{C_a}`).
   For a fixed small chunk `U` this would ask that restriction `U_f^{C_a} ⟶ U_f^{C'_a}` induce a
   weak equivalence of the localizations; its essential surjectivity needs the derived left Kan
   extension along `C'_a ⟶ C_a` to keep values in `U`, which is not among the chunk conditions
   of Definition A.3.4.9.
   So the corollary below assumes that every `C_a` is cofibrant.
2. There is a regular cardinal `κ`, depending only on `A` and `S`, such that homotopy limit
   diagrams in `Fun(Aᵒᵖ, Cat_S)` are stable under `κ`-filtered colimits
   (`exists_isHomotopyLimit_topCone_stable`, from
   `exists_isHomotopyLimit_stable_cardinalFiltered`).
3. `𝒜` is a `κ`-filtered union of small full subcategories which are `C_a`-chunks for every `a`
   (`SimultaneousChunk`, `isCardinalFiltered_simultaneousChunk`, `SimultaneousChunk.exists_mem`).
4. Apply Proposition A.3.6.16 to each such chunk and pass to the colimit
   (`IsExcellentModelCategory.localizedChunkLimits`).

The diagrams `a ↦ U_f^{C_a}[W_a⁻¹]` of Proposition A.3.6.16 (`chunkLocalizationDiagram`, see
`IsExcellentModelCategory.isHomotopyLimit_chunkLocalizationDiagram`) form a functor of the chunk
`U`, along the functors induced by inclusions `U ⊆ U'` (`chunkLocalizationFunctor`). The assembly
of steps (2)–(4) is first proved for any such functor `Z` satisfying the statement of A.3.6.16
(`LocalizedChunkLimitStatement`, `localizedChunkLimits_of_localizedChunkLimitStatement`) and then
applied to `chunkLocalizationFunctor`.

The categories `𝒜_f^{C_a}[W_a⁻¹]` themselves are not small, so they are not objects of `Cat_S`
for the universes of `S`; the printed proof passes to a larger universe, noting that the cardinal
does not change. That step is not formalized: in a larger universe `S` is no longer combinatorial
(it lacks the large colimits), so it would have to be replaced by its extension with the same
presentation, and `Cat_S` with its model structure rebuilt over it. Here the conclusion is stated
for every small `κ`-filtered family of simultaneous chunks: the colimit of their localized
diagrams is a homotopy limit diagram. Together with the fact that the simultaneous chunks form a
`κ`-filtered poset exhausting `𝒜`, this is the content of the printed proof below the universe
enlargement.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Opposite MonoidalCategory

universe w u a

namespace HigherToposTheory

noncomputable section

open WeakExponentialLimit

/-! ### Step (2) for diagrams indexed by a partially ordered set with a largest element -/

section PosetDiagrams

variable {M : Type u} [Category.{w} M] [ModelCategory M] [IsLocallyPresentable.{w} M]

/-- **Step (2) of the proof of HTT Corollary A.3.6.18.** Let `M` be a combinatorial model
category and `A` a small partially ordered set with a largest element. There is a regular cardinal
`κ₀`, depending only on `M` and `A`, such that for every regular `κ ≥ κ₀` the diagrams
`Z : Aᵒᵖ ⥤ M` exhibiting `Z(⊤)` as a homotopy limit of their restriction to `A₀ = A \ {⊤}` are
stable under `κ`-filtered colimits in `Fun(Aᵒᵖ, M)`. Also, the weak equivalences of `M` are stable
under `κ`-filtered colimits. -/
theorem exists_isHomotopyLimit_topCone_stable (I G : MorphismProperty M) [IsSmall.{w} I]
    [IsSmall.{w} G] (hI : I.rlp = trivialFibrations M) (hG : G.rlp = fibrations M)
    (A : Type w) [PartialOrder A] [OrderTop A] :
    letI := hasLimitsOfSize_of_isLocallyPresentable (C := M)
    ∃ κ₀ : Cardinal.{w}, ∀ (κ : Cardinal.{w}) [Fact κ.IsRegular], κ₀ ≤ κ →
      ∀ (J : Type w) [SmallCategory J] [IsCardinalFiltered J κ],
        (weakEquivalences M).IsStableUnderColimitsOfShape J ∧
        ∀ (Z : J ⥤ Aᵒᵖ ⥤ M) (c : Cocone Z), IsColimit c →
          (∀ j, IsHomotopyLimit (topCone (Z.obj j))) → IsHomotopyLimit (topCone c.pt) := by
  let := hasLimitsOfSize_of_isLocallyPresentable (C := M)
  obtain ⟨κ₁, h⟩ := exists_isHomotopyLimit_stable_cardinalFiltered I G hI hG (BelowTop A)ᵒᵖ
  have hIsat : cofibrations M = weakSaturation.{w} I := by
    rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable I, hI, trivialFibrations_llp]
  have hGsat : trivialCofibrations M = weakSaturation.{w} G := by
    rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable G, hG, fibrations_llp]
  obtain ⟨τ, _, -, -, hτ⟩ := smith_accessible_arrowClasses I G hIsat hGsat
  refine ⟨max κ₁ τ, fun κ _ hκ J _ _ ↦ ⟨?_, fun Z c hc hZ ↦ ?_⟩⟩
  · have : IsCardinalFiltered J τ := IsCardinalFiltered.of_le J ((le_max_right _ _).trans hκ)
    let := hτ.closedUnderColimits J
    exact isStableUnderColimitsOfShape_of_arrow _ J
  let R := (Functor.whiskeringLeft _ _ M).obj (belowTopInclusion (A := A)).op
  let E := (evaluation Aᵒᵖ M).obj (op ⊤)
  let π : (Z ⋙ E) ⋙ Functor.const (BelowTop A)ᵒᵖ ⟶ Z ⋙ R :=
    { app j := (topCone (Z.obj j)).π
      naturality j j' g := by
        ext k
        exact ((Z.map g).naturality _).symm }
  exact h κ ((le_max_left _ _).trans hκ) J (Z ⋙ R) (R.mapCocone c) (isColimitOfPreserves R hc)
    (Z ⋙ E) π (topCone c.pt) (E.mapCocone c).ι (isColimitOfPreserves E hc)
    (fun j k ↦ ((c.ι.app j).naturality _).symm) hZ

end PosetDiagrams

/-! ### Step (1): invariance and cofibrant replacement of the index diagram -/

section Invariance

variable {M : Type u} [Category.{w} M] [ModelCategory M] [IsLocallyPresentable.{w} M]
  {I G : MorphismProperty M} [IsSmall.{w} I] [IsSmall.{w} G]
  (hI : I.rlp = trivialFibrations M) (hG : G.rlp = fibrations M)

include hI hG in
/-- Two cocones related by a componentwise weak equivalence of diagrams and a weak equivalence of
their points, compatible with all legs, are homotopy colimits together. -/
theorem isHomotopyColimit_iff_of_weakEquivalence {J : Type w} [SmallCategory J]
    [HasColimitsOfShape J M] {F F' : J ⥤ M} (c : Cocone F) (c' : Cocone F') (φ : F ⟶ F')
    (e : c.pt ⟶ c'.pt) (hφ : ∀ j, WeakEquivalence (φ.app j)) (he : WeakEquivalence e)
    (w : ∀ j, c.ι.app j ≫ e = φ.app j ≫ c'.ι.app j) :
    IsHomotopyColimit c ↔ IsHomotopyColimit c' := by
  have := he
  obtain ⟨R⟩ := exists_projectiveCofibrantReplacement hI hG F
  let R' : ProjectiveCofibrantReplacement F' :=
    ⟨R.diagram, R.hom ≫ φ, (diagramWeakEquivalences_iff _).2 (fun j ↦ by
      let := (diagramWeakEquivalences_iff _).1 R.weakEquivalence j
      change WeakEquivalence (R.hom.app j ≫ φ.app j)
      infer_instance), R.cofibrant⟩
  have hc : R'.comparison c' = R.comparison c ≫ e := by
    apply colimit.hom_ext
    intro j
    rw [R.ι_comparison_assoc, w]
    exact (R'.ι_comparison c' j).trans (Category.assoc _ _ _)
  rw [isHomotopyColimit_iff_of_projectiveReplacement hI hG c R,
    isHomotopyColimit_iff_of_projectiveReplacement hI hG c' R', hc, weakEquivalence_postcomp_iff]

include hI hG in
/-- Cocones at the greatest element are invariant under a componentwise weak equivalence of
covariant diagrams. -/
theorem isHomotopyColimit_topCocone_iff {A : Type w} [PartialOrder A] [OrderTop A]
    [HasColimitsOfShape (BelowTop A) M] {F F' : A ⥤ M} (φ : F ⟶ F')
    (hφ : ∀ a, WeakEquivalence (φ.app a)) :
    IsHomotopyColimit (topCocone F) ↔ IsHomotopyColimit (topCocone F') := by
  exact isHomotopyColimit_iff_of_weakEquivalence hI hG (topCocone F) (topCocone F')
    (Functor.whiskerLeft belowTopInclusion φ) (φ.app ⊤) (fun a ↦ hφ _) (hφ ⊤)
    (fun a ↦ φ.naturality _)

include hI hG in
/-- **Step (1) of the proof of HTT Corollary A.3.6.18.** A diagram `C : A ⥤ M` indexed by a
partially ordered set with a largest element has a projectively cofibrant replacement
`f : C' ⟶ C`: each `C'(a)` is cofibrant, each `f_a` is a weak equivalence, and `C'` exhibits
`C'(⊤)` as a homotopy colimit of its restriction exactly when `C` does. -/
theorem exists_cofibrantReplacement_indexDiagram {A : Type w} [PartialOrder A] [OrderTop A]
    (C : A ⥤ M) :
    ∃ (C' : A ⥤ M) (f : C' ⟶ C), (∀ a, IsCofibrant (C'.obj a)) ∧
      (∀ a, WeakEquivalence (f.app a)) ∧
      (IsHomotopyColimit (topCocone C') ↔ IsHomotopyColimit (topCocone C)) := by
  obtain ⟨R⟩ := exists_projectiveCofibrantReplacement hI hG C
  have hf (a : A) : WeakEquivalence (R.hom.app a) :=
    (diagramWeakEquivalences_iff _).1 R.weakEquivalence a
  refine ⟨R.diagram, R.hom, fun a ↦ ?_, hf, isHomotopyColimit_topCocone_iff hI hG R.hom hf⟩
  let P := projectiveDiagramModelCategory A M I G hI hG
  obtain ⟨-, -, hcof⟩ := projectiveDiagramModelCategory_classes (J := A) I G hI hG
  have hle := (projectiveDiagramCofibrationGeneration P hcof I hI).2.1
  have h := (injectiveCofibrations_iff _).1 (hle _ R.cofibrant) a
  exact (isCofibrant_iff_of_isInitial _ initialIsInitial).2 h

end Invariance

/-! ### The localized chunk diagrams of Proposition A.3.6.16 as a functor of the chunk -/

namespace EnrichedModel

section ChunkFunctoriality

open EnrichedChunk DiagramCurrying
open scoped EnrichedChunk

attribute [local instance] enrichedCategory

set_option backward.isDefEq.respectTransparency false

section Inclusion

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S] [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S] [MonoidalClosed S]
  {𝒜 : Type a} [Category.{w} 𝒜] [EnrichedOrdinaryCategory S 𝒜] [ModelCategory 𝒜]
  {U U' U'' : ObjectProperty 𝒜}

omit [SymmetricCategory S] [ModelCategory S] [IsMonoidalModelCategory S]
  [HasLimitsOfSize.{w, w} S] [MonoidalClosed S] [ModelCategory 𝒜] in
/-- Fibrant diagrams with values in `U ≤ U'` have values in `U'`. -/
theorem fibrantPart_diagramsIn_mono {C : EnrichedCat.{w, u, w} S}
    [ModelCategory (EnrichedFunctorCategory S C 𝒜)] (h : U ≤ U')
    (F : EnrichedFunctorCategory S C 𝒜) (hF : fibrantPart (diagramsIn S C U) F) :
    fibrantPart (diagramsIn S C U') F :=
  ⟨fun x ↦ h _ (hF.1 x), hF.2⟩

omit [SymmetricCategory S] [ModelCategory S] [IsMonoidalModelCategory S]
  [HasLimitsOfSize.{w, w} S] [MonoidalClosed S] in
private theorem enrichedFunctor_comp_id' {X Y : Type*} [EnrichedCategory S X]
    [EnrichedCategory S Y] (Φ : EnrichedFunctor S X Y) :
    Φ.comp S (EnrichedFunctor.id S Y) = Φ :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ by
    change (Φ.map _ _ ≫ 𝟙 _) ≫ 𝟙 _ = _
    simp)

omit [SymmetricCategory S] [ModelCategory S] [IsMonoidalModelCategory S]
  [HasLimitsOfSize.{w, w} S] [MonoidalClosed S] in
private theorem enrichedFunctor_id_comp' {X Y : Type*} [EnrichedCategory S X]
    [EnrichedCategory S Y] (Φ : EnrichedFunctor S X Y) :
    (EnrichedFunctor.id S X).comp S Φ = Φ :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ by
    change (𝟙 _ ≫ Φ.map _ _) ≫ 𝟙 _ = _
    simp)

variable [Small.{w} U.FullSubcategory] [Small.{w} U'.FullSubcategory]
  [Small.{w} U''.FullSubcategory]
  {C C' : EnrichedCat.{w, u, w} S}
  [ModelCategory (EnrichedFunctorCategory S C 𝒜)] [ModelCategory (EnrichedFunctorCategory S C' 𝒜)]

variable (C) in
/-- The inclusion `U_f^C ⟶ U'_f^C` of fibrant diagrams for chunks `U ≤ U'`. -/
def chunkInclusion (h : U ≤ U') :
    fibrantChunk S (diagramsIn S C U) ⟶ fibrantChunk S (diagramsIn S C U') :=
  smallMap (restrictFull (EnrichedFunctor.id S _) (fibrantPart_diagramsIn_mono h))

omit [IsMonoidalModelCategory S] [ModelCategory 𝒜] in
theorem chunkInclusion_refl (h : U ≤ U) : chunkInclusion C h = 𝟙 _ := by
  rw [chunkInclusion, restrictFull_id, smallMap_id]

omit [IsMonoidalModelCategory S] [ModelCategory 𝒜] in
theorem chunkInclusion_comp (h : U ≤ U') (h' : U' ≤ U'') :
    chunkInclusion C h ≫ chunkInclusion C h' = chunkInclusion C (h.trans h') := by
  rw [chunkInclusion, chunkInclusion, chunkInclusion, smallMap_comp, restrictFull_comp]
  exact congrArg smallMap (restrictFull_congr (enrichedFunctor_comp_id' _) _ _)

/-- Restriction of fibrant diagrams commutes with the inclusions of chunks. -/
theorem chunkRestriction_chunkInclusion (hAe : IsEnrichedModelCategory S 𝒜)
    (hP : IsProjectiveModel S C 𝒜) (hP' : IsProjectiveModel S C' 𝒜) (p : C' ⟶ C)
    (h : U ≤ U') :
    chunkRestriction hAe U hP hP' p ≫ chunkInclusion C' h =
      chunkInclusion C h ≫ chunkRestriction hAe U' hP hP' p := by
  rw [chunkRestriction, chunkRestriction, chunkInclusion, chunkInclusion, smallMap_comp,
    smallMap_comp, restrictFull_comp, restrictFull_comp]
  exact congrArg smallMap (restrictFull_congr
    ((enrichedFunctor_comp_id' _).trans (enrichedFunctor_id_comp' _).symm) _ _)

omit [IsMonoidalModelCategory S] [ModelCategory 𝒜] in
/-- The inclusion of chunks carries weak equivalences of `U_f^C` to weak equivalences of
`U'_f^C`. -/
theorem chunkInclusion_weakEquivalence (h : U ≤ U')
    (x : chunkWeakEquivalences S (diagramsIn S C U)) :
    weakEquivalences _ (smallModelArrow (x.1 ≫ chunkInclusion C h)) := by
  refine (mem_transport_comp_iff (weakEquivalences (EnrichedFunctorCategory S C 𝒜))
    (P := fibrantPart (diagramsIn S C U')) ((equivShrink _).symm_apply_apply _).symm
    ((equivShrink _).symm_apply_apply _).symm
    (x.1.map WalkingArrow.Obj.source WalkingArrow.Obj.target)
    ((restrictFull (EnrichedFunctor.id S _) (fibrantPart_diagramsIn_mono h)).map
        (originalObject S _ (x.1.obj WalkingArrow.Obj.source))
        (originalObject S _ (x.1.obj WalkingArrow.Obj.target)))).2 ?_
  have e : (restrictFull (EnrichedFunctor.id S _) (fibrantPart_diagramsIn_mono (C := C) h)).map
      (originalObject S _ (x.1.obj WalkingArrow.Obj.source))
      (originalObject S _ (x.1.obj WalkingArrow.Obj.target)) = 𝟙 _ := rfl
  rw [e]
  exact (congrArg (fun g ↦ weakEquivalences (EnrichedFunctorCategory S C 𝒜)
    ((eHomEquiv S (C := EnrichedFunctorCategory S C 𝒜)).symm g)) (Category.comp_id _)).mpr x.2

end Inclusion

section Localization

variable {S : Type u} [Category.{w} S] [CartesianMonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S] [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S]
  [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] [MonoidalClosed S]
  [HasPushouts (EnrichedCat.{w, u, w} S)]
  {𝒜 : Type a} [Category.{w} 𝒜] [EnrichedOrdinaryCategory S 𝒜] [ModelCategory 𝒜]
  (hAe : IsEnrichedModelCategory S 𝒜)
  {E : EnrichedCat.{w, u, w} S} (i : walkingArrow (𝟙_ S) ⟶ E)
  {U U' U'' : ObjectProperty 𝒜} [Small.{w} U.FullSubcategory] [Small.{w} U'.FullSubcategory]
  [Small.{w} U''.FullSubcategory]

/-- The functor `U_f^C[W⁻¹] ⟶ U'_f^C[W⁻¹]` induced by the inclusion of chunks `U ≤ U'`. -/
def chunkLocalizationInclusion (C : EnrichedCat.{w, u, w} S)
    [ModelCategory (EnrichedFunctorCategory S C 𝒜)] (h : U ≤ U') :
    enrichedLocalization i (chunkFamily U C) ⟶ enrichedLocalization i (chunkFamily U' C) :=
  enrichedLocalizationDesc (chunkInclusion C h ≫ toEnrichedLocalization i _)
    (fun x ↦ enrichedLocalizationCell i (chunkFamily U' C)
      ⟨x.1 ≫ chunkInclusion C h, chunkInclusion_weakEquivalence h x⟩)
    (fun x ↦ by rw [enrichedLocalizationCell_condition, Category.assoc])

omit [IsMonoidalModelCategory S] [HasLimitsOfSize.{0, 0} S] [(weakEquivalences S).IsMonoidal]
  [ModelCategory 𝒜] in
@[reassoc (attr := simp)]
theorem toEnrichedLocalization_chunkLocalizationInclusion (C : EnrichedCat.{w, u, w} S)
    [ModelCategory (EnrichedFunctorCategory S C 𝒜)] (h : U ≤ U') :
    toEnrichedLocalization i (chunkFamily U C) ≫ chunkLocalizationInclusion i C h =
      chunkInclusion C h ≫ toEnrichedLocalization i (chunkFamily U' C) :=
  toEnrichedLocalization_desc _ _ _

omit [IsMonoidalModelCategory S] [HasLimitsOfSize.{0, 0} S] [(weakEquivalences S).IsMonoidal]
  [ModelCategory 𝒜] in
@[reassoc (attr := simp)]
theorem enrichedLocalizationCell_chunkLocalizationInclusion (C : EnrichedCat.{w, u, w} S)
    [ModelCategory (EnrichedFunctorCategory S C 𝒜)] (h : U ≤ U')
    (x : chunkWeakEquivalences S (diagramsIn S C U)) :
    enrichedLocalizationCell i (chunkFamily U C) x ≫ chunkLocalizationInclusion i C h =
      enrichedLocalizationCell i (chunkFamily U' C)
        ⟨x.1 ≫ chunkInclusion C h, chunkInclusion_weakEquivalence h x⟩ :=
  enrichedLocalizationCell_desc _ _ _ _

variable {A : Type w} [PartialOrder A] (C : A ⥤ EnrichedCat.{w, u, w} S)
  [∀ a, ModelCategory (EnrichedFunctorCategory S (C.obj a) 𝒜)]
  (hP : ∀ a, IsProjectiveModel S (C.obj a) 𝒜)

omit [HasLimitsOfSize.{0, 0} S] [(weakEquivalences S).IsMonoidal] in
/-- The inclusions of chunks are natural in `a`. -/
theorem chunkLocalizationInclusion_naturality (h : U ≤ U') {a b : Aᵒᵖ} (f : a ⟶ b) :
    (chunkLocalizationDiagram hAe U i C hP).map f ≫
        chunkLocalizationInclusion i (C.obj b.unop) h =
      chunkLocalizationInclusion i (C.obj a.unop) h ≫
        (chunkLocalizationDiagram hAe U' i C hP).map f := by
  refine enrichedLocalization_hom_ext ?_ (fun x ↦ ?_)
  · rw [toEnrichedLocalization_chunkLocalizationDiagram_map_assoc,
      toEnrichedLocalization_chunkLocalizationInclusion,
      toEnrichedLocalization_chunkLocalizationInclusion_assoc,
      toEnrichedLocalization_chunkLocalizationDiagram_map, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) (chunkRestriction_chunkInclusion hAe (hP _) (hP _) _ h)
  · rw [enrichedLocalizationCell_chunkLocalizationDiagram_map_assoc,
      enrichedLocalizationCell_chunkLocalizationInclusion,
      enrichedLocalizationCell_chunkLocalizationInclusion_assoc,
      enrichedLocalizationCell_chunkLocalizationDiagram_map]
    congr 1
    refine Subtype.ext ?_
    change (x.1 ≫ chunkRestriction hAe U (hP _) (hP _) _) ≫ chunkInclusion _ h =
      (x.1 ≫ chunkInclusion _ h) ≫ chunkRestriction hAe U' (hP _) (hP _) _
    rw [Category.assoc, Category.assoc, chunkRestriction_chunkInclusion]

/-- **The localized chunk diagrams of HTT Proposition A.3.6.16, as a functor of the chunk.** For
a monotone family `p ↦ V p` of small full subcategories of `𝒜`, the diagrams
`a ↦ (V p)_f^{C_a}[W_a⁻¹]` (`chunkLocalizationDiagram`) with the functors induced by the
inclusions `V p ⊆ V q`. -/
@[simps obj]
def chunkLocalizationFunctor {P : Type*} [Preorder P] (V : P → ObjectProperty 𝒜)
    [∀ p, Small.{w} (V p).FullSubcategory] (hV : Monotone V) :
    P ⥤ (Aᵒᵖ ⥤ EnrichedCat.{w, u, w} S) where
  obj p := chunkLocalizationDiagram hAe (V p) i C hP
  map {p q} g :=
    { app a := chunkLocalizationInclusion i (C.obj a.unop) (hV (leOfHom g))
      naturality _ _ f := chunkLocalizationInclusion_naturality hAe i C hP _ f }
  map_id p := by
    ext a : 2
    refine enrichedLocalization_hom_ext ?_ (fun x ↦ ?_)
    · rw [toEnrichedLocalization_chunkLocalizationInclusion, chunkInclusion_refl]
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    · rw [enrichedLocalizationCell_chunkLocalizationInclusion]
      refine (congrArg (enrichedLocalizationCell i _) (Subtype.ext ?_)).trans
        (Category.comp_id _).symm
      change x.1 ≫ chunkInclusion _ _ = x.1
      rw [chunkInclusion_refl, Category.comp_id]
  map_comp {p q r} g g' := by
    ext a : 2
    refine enrichedLocalization_hom_ext ?_ (fun x ↦ ?_)
    · change _ = toEnrichedLocalization i _ ≫ chunkLocalizationInclusion i _ _ ≫
        chunkLocalizationInclusion i _ _
      rw [toEnrichedLocalization_chunkLocalizationInclusion,
        toEnrichedLocalization_chunkLocalizationInclusion_assoc,
        toEnrichedLocalization_chunkLocalizationInclusion, ← Category.assoc, chunkInclusion_comp]
    · change _ = enrichedLocalizationCell i _ x ≫ chunkLocalizationInclusion i _ _ ≫
        chunkLocalizationInclusion i _ _
      rw [enrichedLocalizationCell_chunkLocalizationInclusion,
        enrichedLocalizationCell_chunkLocalizationInclusion_assoc,
        enrichedLocalizationCell_chunkLocalizationInclusion]
      refine congrArg (enrichedLocalizationCell i _) (Subtype.ext ?_)
      change x.1 ≫ chunkInclusion _ _ = (x.1 ≫ chunkInclusion _ _) ≫ chunkInclusion _ _
      rw [Category.assoc, chunkInclusion_comp]

end Localization

end ChunkFunctoriality

end EnrichedModel

/-! ### Steps (3) and (4) -/

section Corollary

open EnrichedModel

attribute [local instance] enrichedCategory

variable {S : Type u} [Category.{w} S] [CartesianMonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S] [IsMonoidalModelCategory S] [MonoidalClosed S] [HasLimitsOfSize.{w, w} S]
  [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal]
  (hS : IsExcellentModelCategory S)
  (𝒜 : Type a) [Category.{w} 𝒜] [EnrichedOrdinaryCategory S 𝒜] [ModelCategory 𝒜]
  {A : Type w} [PartialOrder A] [OrderTop A] (C : A ⥤ EnrichedCat.{w, u, w} S)
  [∀ a, ModelCategory (EnrichedFunctorCategory S (C.obj a) 𝒜)]

/-- The small full subcategories of `𝒜` which are chunks and `C_a`-chunks for every `a ∈ A`,
ordered by inclusion. -/
abbrev IndexChunk : Type a := SimultaneousChunk S 𝒜 (fun a : A ↦ (C.obj a : Type w))

/-- **The statement of HTT Proposition A.3.6.16** (printed pp. 903–904), for given localized chunk
diagrams `Z`, where `Z U` stands for the diagram `a ↦ U_f^{C_a}[W_a⁻¹]` in `Fun(Aᵒᵖ, Cat_S)`. It
holds for `Z = chunkLocalizationFunctor` by
`IsExcellentModelCategory.isHomotopyLimit_chunkLocalizationDiagram`; see
`IsExcellentModelCategory.localizedChunkLimits`.
Let `U` be a chunk such that

* (a) each `C_a` is cofibrant and `U` is a `C_a`-chunk,
* (b) `C` exhibits `C_∞` as a homotopy colimit of its restriction to `A₀ = A \ {∞}`,
* (c) `U` is small.

Then `Z U` exhibits `Z U (∞)` as a homotopy limit of its restriction to `A₀`. In `IndexChunk` the
chunk conditions of (a) and the smallness (c) are part of the data of `U`. -/
def LocalizedChunkLimitStatement (Z : IndexChunk 𝒜 C ⥤ (Aᵒᵖ ⥤ EnrichedCat.{w, u, w} S)) : Prop :=
  letI := hS.enrichedModel
  letI := hS.hasColimitsOfSize_enrichedCat
  letI := hS.isLocallyPresentable_enrichedCat
  letI := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{w, u, w} S)
  ∀ U : IndexChunk 𝒜 C, (∀ a, IsCofibrant (C.obj a)) → IsHomotopyColimit (topCocone C) →
    IsHomotopyLimit (topCone (Z.obj U))

/-- **The assembly of HTT Corollary A.3.6.18 from Proposition A.3.6.16** (printed p. 905), for any
localized chunk diagrams `Z` satisfying the statement of A.3.6.16. Let `S` be an
excellent model category whose monoidal structure is the Cartesian product, `𝒜` a combinatorial
`S`-enriched model category, `A` a partially ordered set with a largest element and `C` a diagram
of cofibrant small `S`-enriched categories which exhibits `C_∞` as a homotopy colimit of its
restriction to `A₀`. Let `Z` be localized chunk diagrams for which the statement of Proposition
A.3.6.16 holds. Then there is a regular cardinal `κ₀`, depending only on `A` and `S`, such that for
every regular `κ ≥ κ₀`:

* the small chunks of `𝒜` which are `C_a`-chunks for all `a` form a `κ`-filtered poset,
* they exhaust `𝒜`,
* for every small `κ`-filtered family of them, the colimit of their localized diagrams exhibits
  its value at `∞` as a homotopy limit of its restriction to `A₀`.

The printed proof concludes by taking the colimit over all such chunks, which is a colimit in a
larger universe; see the module documentation. -/
theorem localizedChunkLimits_of_localizedChunkLimitStatement
    (hA : IsCombinatorialModelCategory.{w} 𝒜) (hAe : IsEnrichedModelCategory S 𝒜)
    (hP : ∀ a, IsProjectiveModel S (C.obj a) 𝒜)
    (Z : IndexChunk 𝒜 C ⥤ (Aᵒᵖ ⥤ EnrichedCat.{w, u, w} S))
    (h16 : LocalizedChunkLimitStatement hS 𝒜 C Z)
    (hcof : letI := hS.enrichedModel; ∀ a, IsCofibrant (C.obj a))
    (hb : letI := hS.enrichedModel; letI := hS.hasColimitsOfSize_enrichedCat
      IsHomotopyColimit (topCocone C)) :
    letI := hS.enrichedModel
    letI := hS.isLocallyPresentable_enrichedCat
    letI := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{w, u, w} S)
    ∃ κ₀ : Cardinal.{w}, ∀ (κ : Cardinal.{w}) [Fact κ.IsRegular], κ₀ ≤ κ →
      IsCardinalFiltered (IndexChunk 𝒜 C) κ ∧ (∀ X : 𝒜, ∃ U : IndexChunk 𝒜 C, U.1 X) ∧
      ∀ (J : Type w) [SmallCategory J] [IsCardinalFiltered J κ] (D : J ⥤ IndexChunk 𝒜 C)
        (c : Cocone (D ⋙ Z)), IsColimit c → IsHomotopyLimit (topCone c.pt) := by
  let := hS.enrichedModel
  let := hS.isLocallyPresentable_enrichedCat
  let := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{w, u, w} S)
  obtain ⟨I, G, hIs, hGs, hI, hG⟩ := hS.enrichedModel_exists_rlpGenerators
  let := hIs
  let := hGs
  obtain ⟨κ₀, h⟩ := exists_isHomotopyLimit_topCone_stable I G hI hG A
  exact ⟨κ₀, fun κ _ hκ ↦ ⟨isCardinalFiltered_simultaneousChunk hS hA hAe hP κ,
    SimultaneousChunk.exists_mem hS hA hAe hP,
    fun J _ _ D c hc ↦ (h κ hκ J).2 (D ⋙ Z) c hc (fun j ↦ h16 _ hcof hb)⟩⟩

/-- **HTT Corollary A.3.6.18 for cofibrant `C_a`, below the universe enlargement** (printed
p. 905), with Proposition A.3.6.16 discharged. Let `S` be an excellent model category whose
monoidal structure is the Cartesian product, `𝒜` a combinatorial `S`-enriched model category,
`A` a partially ordered set with a largest element and `C` a diagram of cofibrant small
`S`-enriched categories, each `𝒜^{C_a}` with the projective model structure, which exhibits `C_∞`
as a homotopy colimit of its restriction to `A₀`. Localizations are those of HTT Notation A.3.5.1
for an attachment `[1]_S → E → [1]~_S`. Then there is a regular cardinal `κ₀`, depending only on
`A` and `S`, such that for every regular `κ ≥ κ₀`:

* the small chunks `U` of `𝒜` which are `C_a`-chunks for all `a` form a `κ`-filtered poset,
* they exhaust `𝒜`,
* for each of them, `{U_f^{C_a}[W_a⁻¹]}` exhibits `U_f^{C_∞}[W_∞⁻¹]` as a homotopy limit of its
  restriction to `A₀` (Proposition A.3.6.16),
* for every small `κ`-filtered family of them, the colimit of the diagrams
  `{U_f^{C_a}[W_a⁻¹]}` (`chunkLocalizationFunctor`, along the inclusions of chunks) exhibits its
  value at `∞` as a homotopy limit of its restriction to `A₀`.

The printed statement concerns `𝒜_f^{C_a}[W_a⁻¹]`, the colimit over all simultaneous chunks,
which is not small; see the module documentation. -/
theorem EnrichedModel.IsExcellentModelCategory.localizedChunkLimits
    (hA : IsCombinatorialModelCategory.{w} 𝒜) (hAe : IsEnrichedModelCategory S 𝒜)
    (hP : ∀ a, IsProjectiveModel S (C.obj a) 𝒜)
    {E : EnrichedCat.{w, u, w} S} (i : walkingArrow (𝟙_ S) ⟶ E) (e : E ⟶ walkingIsomorphism S)
    (he : i ≫ e = walkingArrowToIsomorphism S)
    (hi : letI := hS.enrichedModel; Cofibration i)
    (hwe : letI := hS.enrichedModel; WeakEquivalence e)
    (hcof : letI := hS.enrichedModel; ∀ a, IsCofibrant (C.obj a))
    (hb : letI := hS.enrichedModel; letI := hS.hasColimitsOfSize_enrichedCat
      IsHomotopyColimit (topCocone C)) :
    letI := hS.enrichedModel
    letI := hS.isLocallyPresentable_enrichedCat
    letI := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{w, u, w} S)
    ∃ κ₀ : Cardinal.{w}, ∀ (κ : Cardinal.{w}) [Fact κ.IsRegular], κ₀ ≤ κ →
      IsCardinalFiltered (IndexChunk 𝒜 C) κ ∧ (∀ X : 𝒜, ∃ U : IndexChunk 𝒜 C, U.1 X) ∧
      (∀ U : IndexChunk 𝒜 C,
        IsHomotopyLimit (topCone (chunkLocalizationDiagram hAe U.1 i C hP))) ∧
      ∀ (J : Type w) [SmallCategory J] [IsCardinalFiltered J κ] (D : J ⥤ IndexChunk 𝒜 C)
        (c : Cocone (D ⋙ chunkLocalizationFunctor hAe i C hP Subtype.val (fun _ _ h ↦ h))),
        IsColimit c → IsHomotopyLimit (topCone c.pt) := by
  let := hS.enrichedModel
  let := hS.isLocallyPresentable_enrichedCat
  let := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{w, u, w} S)
  have h16 (U : IndexChunk 𝒜 C) :
      IsHomotopyLimit (topCone (chunkLocalizationDiagram hAe U.1 i C hP)) :=
    hS.isHomotopyLimit_chunkLocalizationDiagram hA hAe C hP U.1
      (fun a ↦ ⟨hcof a, U.isDiagramChunk a⟩) hb i e he hi hwe
  obtain ⟨κ₀, h⟩ := localizedChunkLimits_of_localizedChunkLimitStatement hS 𝒜 C hA hAe hP
    (chunkLocalizationFunctor hAe i C hP Subtype.val (fun _ _ h ↦ h)) (fun U _ _ ↦ h16 U) hcof hb
  exact ⟨κ₀, fun κ _ hκ ↦ ⟨(h κ hκ).1, (h κ hκ).2.1, h16, (h κ hκ).2.2⟩⟩

end Corollary

end

end HigherToposTheory
