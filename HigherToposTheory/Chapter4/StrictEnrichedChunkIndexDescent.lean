module

public import HigherToposTheory.Chapter4.StrictEnrichedChunkEvaluationDescent
import all HigherToposTheory.Chapter4.StrictEnrichedChunkEvaluationDescent
import LeanFormalizations.Quasicategories.EnrichedOverNerve

/-!
# Reducing product support to the original index

A descended product diagram has supported slices if the original index
admits representatives with chunk support. The slices are assembled in a
small enlargement of the diagram chunk preserving its essential image.
For a cofibrant original index, a section of its actual Bergner resolution
supplies the required representatives.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty MonoidalCategory
open LeanFormalizations.Quasicategories
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.EnrichedChunkPathObject
open HigherToposTheory.JoyalBergner

namespace HigherToposTheory.StrictSimplicialDiagrams

universe s a h

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] kanQuillenModelCategory

variable {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory SSet.{s} A]
  [ModelCategory A] [IsLocallyPresentable.{s} A]
  {U : ObjectProperty A} [Small.{s} U.FullSubcategory]
  (C : SmallSimplicialCategory.{s}) [ModelCategory SmallSimplicialCategory.{s}]
  (T : EnrichedTensors SSet.{s} A) (R : EnrichedCotensors SSet.{s} A) (hT : T.IsModelCompatible)
  (I J : MorphismProperty A) [IsSmall.{s} I] [IsSmall.{s} J]
  (hI : I.rlp = trivialFibrations A) (hJ : J.rlp = fibrations A)
  (hC : cofibrations SmallSimplicialCategory.{s} = weakSaturation.{s} bergnerGenerators)
  (hW : weakEquivalences SmallSimplicialCategory.{s} = bergnerWeakEquivalences)

local notation "Cof" => (CofibrantObject.HoCat.resolutionObj (C : SmallSimplicialCategory) : SmallSimplicialCategory)
local notation "pC" => CofibrantObject.HoCat.pResolutionObj (C : SmallSimplicialCategory)
local notation "L" => MorphismProperty.Q bergnerWeakEquivalences

include hC hW in
/-- Cofibrant indices admit representatives with original chunk support.
The section is a lift along the literal Bergner resolution. -/
theorem hasChunkRepresentativesAfterReplacement_of_isCofibrant [IsCofibrant C]
    (K : SimplicialChunk U) :
    hasChunkRepresentativesAfterReplacement T R hT I J hI hJ C U := by
  let M := projectiveModel Cof T R hT I J hI hJ
  let := M.model
  unfold hasChunkRepresentativesAfterReplacement
  intro C' p Qs G
  let q₀ : Cof ⟶ C := pC
  let sq : CommSq (initial.to Cof) (initial.to C) q₀ (𝟙 C) := ⟨initial.hom_ext _ _⟩
  let : sq.HasLift := (ModelCategory.cm4b (initial.to C) q₀).sq_hasLift sq
  let j : C ⟶ Cof := sq.lift
  have hj : j ≫ q₀ = 𝟙 C := sq.fac_right
  let F := j.comp SSet.{s} G
  refine ⟨underlyingDiagram F, (fun x ↦ (F.obj x).property.1), ?_⟩
  let : IsIso ((L).map q₀) :=
    Localization.inverts L bergnerWeakEquivalences _ (hW ▸ mem_weakEquivalences q₀)
  have hcomp : (L).map q₀ ≫ (L).map j = 𝟙 _ := by
    apply (cancel_mono ((L).map q₀)).1
    rw [Category.assoc, ← Functor.map_comp, hj, (L).map_id, Category.id_comp, Category.comp_id]
  have he : (L).map (shrinkTarget (q₀.comp SSet.{s} F)) = (L).map (shrinkTarget G) := by
    change (L).map (shrinkTarget ((q₀ ≫ j).comp SSet.{s} G)) = _
    rw [shrinkTarget_precomp, Functor.map_comp, Functor.map_comp, Category.assoc, ← Category.assoc
      ((L).map q₀), hcomp, Category.id_comp]
  exact projective_diagrams_iso_of_localized_eq_of_isCofibrant M R hT K hC hW _ _ he

variable (D : SmallSimplicialCategory.{s})

local notation "Prod" => SimplicialCategoryProduct.obj C D
local notation "CoProd" => (CofibrantObject.HoCat.resolutionObj (Prod : SmallSimplicialCategory) : SmallSimplicialCategory)
local notation "pProd" => CofibrantObject.HoCat.pResolutionObj (Prod : SmallSimplicialCategory)

private def pointInclusion (d : D) : C ⟶ Prod :=
  SimplicialCategoryProduct.pair (𝟙 C)
    (EnrichedOver.constant SSet.{s} C (show ForgetEnrichment SSet.{s} D from d))

omit [Small.{s} U.FullSubcategory] in
include hC in
/-- If the original index supports descent, a descended product diagram
has each of its original slices in the essential image of the diagram chunk. -/
private theorem supported_slices_of_projectiveDescent
    (M : ProjectiveModel C T)
    (hbase : hasChunkRepresentativesAfterReplacement T R hT I J hI hJ C U)
    (F : EnrichedFunctorCategory SSet Prod A)
    (G : EnrichedFunctor SSet.{s} CoProd (BifibrantChunk U))
    (e : letI := (projectiveModel CoProd T R hT I J hI hJ).model
      let Qe := (weakEquivalences (EnrichedFunctorCategory SSet CoProd A)).Q
      Qe.obj ((EnrichedFunctorCategory.restriction A pProd).obj F) ≅ Qe.obj (underlyingDiagram G))
    (d : D) :
    letI := M.model
    let Qc := (weakEquivalences (EnrichedFunctorCategory SSet C A)).Q
    ∃ Z : EnrichedFunctorCategory SSet C A, diagramsIn C U Z ∧
      Nonempty (Qc.obj Z ≅ Qc.obj ((EnrichedFunctorCategory.restriction A (pointInclusion C D d)).obj F)) := by
  let := M.model
  let Mc := projectiveModel Cof T R hT I J hI hJ
  let Me := projectiveModel CoProd T R hT I J hI hJ
  let := Mc.model
  let := Me.model
  intro Qc
  let p₀ : Cof ⟶ C := pC
  let p₁ : CoProd ⟶ Prod := pProd
  let s := pointInclusion C D d
  let sq : CommSq (initial.to CoProd) (initial.to Cof) p₁ (p₀ ≫ s) := ⟨initial.hom_ext _ _⟩
  let : sq.HasLift := (ModelCategory.cm4b (initial.to Cof) p₁).sq_hasLift sq
  let k : Cof ⟶ CoProd := sq.lift
  let G' := k.comp SSet.{s} G
  obtain ⟨Z, hZ, ⟨eZ⟩⟩ := hbase G'
  refine ⟨Z, hZ, (bergnerCofibrantReplacement_diagramIso_iff T R C hC hT I J hI hJ Mc M _ _).1 ?_⟩
  let φ := modelLocalizedRestriction k Mc.weakEquivalences_eq Me.weakEquivalences_eq
  let j := modelLocalizedRestrictionComparison k Mc.weakEquivalences_eq Me.weakEquivalences_eq
  let Qr := (weakEquivalences (EnrichedFunctorCategory SSet Cof A)).Q
  have hk : k.comp SSet.{s} p₁ = p₀.comp SSet.{s} s := sq.fac_right
  let i : ((EnrichedFunctorCategory.restriction A k).obj ((EnrichedFunctorCategory.restriction A p₁).obj F)) ≅ ((EnrichedFunctorCategory.restriction A p₀).obj ((EnrichedFunctorCategory.restriction A s).obj F)) :=
    (restrictionCompIso (A := A) k p₁).app F ≪≫
      eqToIso (congrArg (fun g : Cof ⟶ Prod ↦ (EnrichedFunctorCategory.restriction A g).obj F) hk) ≪≫
        ((restrictionCompIso (A := A) p₀ s).app F).symm
  let e' := (j.app ((EnrichedFunctorCategory.restriction A p₁).obj F)).symm ≪≫ φ.mapIso e ≪≫ j.app (underlyingDiagram G)
  exact ⟨eZ ≪≫ e'.symm ≪≫ Qr.mapIso i⟩

omit [ModelCategory A] [IsLocallyPresentable.{s} A] [ModelCategory SmallSimplicialCategory.{s}] in
private theorem pointInclusion_slice (F : EnrichedFunctor SSet.{s} Prod A) (d : D) :
    (EnrichedFunctorCategory.restriction A (pointInclusion C D d)).obj (of F) = diagramSlice F d := by
  apply congrArg of
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
  rw [eqToHom_refl, Category.comp_id]
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro f
  rfl

omit [IsLocallyPresentable.{s} A] [ModelCategory SmallSimplicialCategory.{s}] in
private theorem projective_diagrams_iso_uncurry
    (M : ProjectiveModel C T)
    (M' : letI := M.model; ProjectiveModel D (diagramTensors (C := C) T))
    (N : ProjectiveModel Prod T)
    (F G : EnrichedFunctorCategory SSet D (EnrichedFunctorCategory SSet C A)) :
    letI := M.model
    letI := M'.model
    letI := N.model
    let Qd := (weakEquivalences (EnrichedFunctorCategory SSet D (EnrichedFunctorCategory SSet C A))).Q
    let Qp := (weakEquivalences (EnrichedFunctorCategory SSet Prod A)).Q
    Nonempty (Qd.obj F ≅ Qd.obj G) →
      Nonempty (Qp.obj (uncurryEnrichedDiagrams.obj F) ≅ Qp.obj (uncurryEnrichedDiagrams.obj G)) := by
  let := M.model
  let := M'.model
  let := N.model
  intro Qd Qp ⟨e⟩
  let uncur : EnrichedFunctorCategory SSet D (EnrichedFunctorCategory SSet C A) ⥤
      EnrichedFunctorCategory SSet Prod A := uncurryEnrichedDiagrams
  have hinv : (weakEquivalences _).IsInvertedBy (uncur ⋙ Qp) := by
    intro X Y f hf
    apply Localization.inverts Qp (weakEquivalences _)
    rw [N.weakEquivalences_eq]
    intro q
    change weakEquivalences A (component (uncurryTransformation f) q)
    rw [uncurryEnrichedDiagrams_map_component]
    have h := M'.weakEquivalences_eq ▸ hf
    exact (M.weakEquivalences_eq ▸ h q.2 : EnrichedFunctorCategory.diagramWeakEquivalences
      (component f q.2)) q.1
  let liftUncurry := Localization.lift (uncur ⋙ Qp) hinv Qd
  let i := Localization.fac (uncur ⋙ Qp) hinv Qd
  exact ⟨(i.app F).symm ≪≫ liftUncurry.mapIso e ≪≫ i.app G⟩

variable [LocallySmall.{s} A] [IsCofibrant D]

local notation "Diagram" => EnrichedFunctorCategory SSet C A
local notation "P₀" => diagramsIn C U

include hC hW in
/-- Supported descent on the original index implies supported descent on
products with cofibrant tests. -/
theorem hasChunkRepresentativesAfterReplacement_product
    (M : ProjectiveModel C T) (N : ProjectiveModel Prod T)
    (K : letI := M.model; SimplicialChunk (diagramsIn C U))
    (hbase : hasChunkRepresentativesAfterReplacement T R hT I J hI hJ C U) :
    hasChunkRepresentativesAfterReplacement T R hT I J hI hJ Prod U := by
  let := M.model
  let := N.model
  let Me := projectiveModel CoProd T R hT I J hI hJ
  let := Me.model
  unfold hasChunkRepresentativesAfterReplacement
  intro E' p Qe G
  obtain ⟨F, ⟨e⟩⟩ := exists_projectiveDiagram_of_bergnerCofibrantReplacement
    T R Prod hC hT I J hI hJ Me N (underlyingDiagram G)
  let X := curryEnrichedDiagrams.obj F
  let Qc := (weakEquivalences Diagram).Q
  have hs (d : D) : ((P₀).ι ⋙ Qc).essImage (Qc.obj (X.toEnrichedFunctor.obj d)) := by
    obtain ⟨Z, hZ, ⟨eZ⟩⟩ := supported_slices_of_projectiveDescent C T R hT I J hI hJ hC D M
      hbase F G e d
    exact ⟨⟨Z, hZ⟩, ⟨eZ ≪≫ Qc.mapIso (eqToIso (pointInclusion_slice C D F.toEnrichedFunctor d))⟩⟩
  let W : ObjectProperty Diagram := fun Z ↦ P₀ Z ∨ Z ∈ Set.range X.toEnrichedFunctor.obj
  let : Small.{s} (Subtype P₀) := smallStrictDiagramsWithValues U
  let : ObjectProperty.Small.{s} W := by
    let seedOf : Subtype P₀ ⊕ D → Subtype W :=
      Sum.elim (fun z ↦ ⟨z.val, Or.inl z.property⟩)
        (fun d ↦ ⟨X.toEnrichedFunctor.obj d, Or.inr ⟨d, rfl⟩⟩)
    apply small_of_surjective (f := seedOf)
    rintro ⟨Y, hy | ⟨d, rfl⟩⟩
    · exact ⟨Sum.inl ⟨Y, hy⟩, rfl⟩
    · exact ⟨Sum.inr d, rfl⟩
  have hess : (W.ι ⋙ Qc).essImage = ((P₀).ι ⋙ Qc).essImage := by
    ext Y
    constructor
    · rintro ⟨Z, ⟨eZ⟩⟩
      rcases Z.property with hZ | ⟨d, hd⟩
      · exact ⟨⟨Z.obj, hZ⟩, ⟨eZ⟩⟩
      · obtain ⟨Y, ⟨eY⟩⟩ := hs d
        exact ⟨Y, ⟨eY ≪≫ Qc.mapIso (eqToIso hd) ≪≫ eZ⟩⟩
    · rintro ⟨Z, ⟨eZ⟩⟩
      exact ⟨⟨Z.obj, Or.inl Z.property⟩, ⟨eZ⟩⟩
  let Td := diagramTensors (C := C) T
  let Rd := diagramCotensors (C := C) R
  let : IsLocallyPresentable.{s} Diagram := EnrichedFunctorCategory.isLocallyPresentable C T R
  let FI := evaluationGenerators (fun x : C ↦ T.freeEvaluation x) I
  let FJ := evaluationGenerators (fun x : C ↦ T.freeEvaluation x) J
  have hFI : FI.rlp = trivialFibrations Diagram := by
    rw [evaluationGenerators_rlp _ (fun x ↦ T.freeEvaluationAdjunction x), hI]
    change componentwise (fibrations A ⊓ weakEquivalences A) = fibrations Diagram ⊓ weakEquivalences Diagram
    rw [M.fibrations_eq, M.weakEquivalences_eq, componentwise_inf]
  have hFJ : FJ.rlp = fibrations Diagram := by
    rw [evaluationGenerators_rlp _ (fun x ↦ T.freeEvaluationAdjunction x), hJ, M.fibrations_eq]
  obtain ⟨V, hWV, hV, ⟨KV⟩, _, hessV⟩ :=
    exists_small_simultaneous_simplicial_chunks (fun _ : Unit ↦ D) Td Rd M.compatible FI FJ hFI hFJ W
  let M' := projectiveModel D Td Rd M.compatible FI FJ hFI hFJ
  let := M'.model
  let := hV
  let : Small.{s} V.FullSubcategory := small_of_injective
    (f := fun x : V.FullSubcategory ↦ (⟨x.obj, x.property⟩ : Subtype V))
    (fun _ _ e ↦ ObjectProperty.FullSubcategory.ext (congrArg Subtype.val e))
  let : Small.{s} (P₀).FullSubcategory := small_of_injective
    (f := fun x : (P₀).FullSubcategory ↦ (⟨x.obj, x.property⟩ : Subtype P₀))
    (fun _ _ e ↦ ObjectProperty.FullSubcategory.ext (congrArg Subtype.val e))
  have hPV : P₀ ≤ V := fun x hx ↦ hWV x (Or.inl hx)
  let j := fullInclusion (show bifibrantObjects P₀ ≤ bifibrantObjects V from
    fun x hx ↦ ⟨hPV x hx.1, hx.2⟩)
  have hj : bergnerWeakEquivalences (smallMap j) :=
    smallBifibrantInclusion_bergnerWeakEquivalences Td Rd M.compatible K KV hPV (hessV.trans hess)
  let : IsIso ((L).map (smallMap j)) := Localization.inverts L bergnerWeakEquivalences _ hj
  obtain ⟨Z, Y, _, hY, ⟨l, hl⟩, ⟨r, hr⟩⟩ :=
    KV.exists_bifibrantFamily Td Rd X (fun d ↦ hWV _ (Or.inr ⟨d, rfl⟩))
  let H : EnrichedFunctor SSet.{s} D (BifibrantChunk V) :=
    { obj d := ⟨Y.toEnrichedFunctor.obj d, hY d⟩
      map := Y.toEnrichedFunctor.map
      map_id := Y.toEnrichedFunctor.map_id
      map_comp := Y.toEnrichedFunctor.map_comp }
  let B := smallModel (BifibrantChunk P₀)
  let (X Y : B) : (X ⟶[SSet.{s}] Y).KanComplex := by
    let : IsCofibrant (originalObject (BifibrantChunk P₀) X).obj :=
      (originalObject (BifibrantChunk P₀) X).property.2.1
    let : IsFibrant (originalObject (BifibrantChunk P₀) Y).obj :=
      (originalObject (BifibrantChunk P₀) Y).property.2.2
    exact Td.kanComplex_hom Rd M.compatible _ _
  let := isFibrant_of_locallyKan B hC hW
  let : (L).IsLocalization (weakEquivalences SmallSimplicialCategory.{s}) := by
    rw [hW]
    infer_instance
  obtain ⟨g, hg⟩ := map_surjective_of_isLocalization L D B
    ((L).map (shrinkTarget H) ≫ inv ((L).map (smallMap j)))
  let H' := g.comp SSet.{s} (toOriginal (BifibrantChunk P₀))
  have he : (L).map (shrinkTarget (H'.comp SSet.{s} j)) = (L).map (shrinkTarget H) := by
    rw [← shrinkTarget_comp_smallMap, Functor.map_comp, toOriginal_shrinkTarget, hg,
      Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  obtain ⟨eH⟩ := projective_diagrams_iso_of_localized_eq_of_isCofibrant M' Rd M.compatible
    KV hC hW _ _ he
  have hleft : underlyingDiagram (H'.comp SSet.{s} j) = underlyingDiagram H' := by
    apply congrArg of
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
    change (H'.map x y ≫ 𝟙 _) ≫ 𝟙 _ = H'.map x y
    simp
  let Wi := weakEquivalences (EnrichedFunctorCategory SSet D Diagram)
  let Qi := Wi.Q
  have hl' : weakEquivalences (EnrichedFunctorCategory SSet D Diagram) l := by
    rw [M'.weakEquivalences_eq]
    exact fun d ↦ (hl d).2
  have hr' : weakEquivalences (EnrichedFunctorCategory SSet D Diagram) r := by
    rw [M'.weakEquivalences_eq]
    exact fun d ↦ (hr d).2
  let : IsIso (Qi.map l) := Localization.inverts Qi Wi l hl'
  let : IsIso (Qi.map r) := Localization.inverts Qi Wi r hr'
  have hX : Nonempty (Qi.obj (underlyingDiagram H') ≅ Qi.obj X) :=
    ⟨(eqToIso (congrArg Qi.obj hleft.symm)) ≪≫ eH ≪≫ (asIso (Qi.map r)).symm ≪≫ asIso (Qi.map l)⟩
  let F' : EnrichedFunctorCategory SSet.{s} Prod A := uncurryEnrichedDiagrams.obj (underlyingDiagram H')
  have hF' : diagramsIn Prod U F' := fun q ↦ (H'.obj q.2).property.1 q.1
  have eF : uncurryEnrichedDiagrams.obj X = F := by
    change of (uncurryEnriched (curryEnriched F.toEnrichedFunctor)) = F
    rw [uncurryEnriched_curryEnriched]
    rfl
  obtain ⟨e'⟩ := projective_diagrams_iso_uncurry C T D M M' N (underlyingDiagram H') X hX
  rw [eF] at e'
  obtain ⟨e''⟩ := (bergnerCofibrantReplacement_diagramIso_iff T R Prod hC hT I J hI hJ
    Me N F' F).2 ⟨e'⟩
  exact ⟨F', hF', ⟨e'' ≪≫ e⟩⟩

omit [IsCofibrant D] in
include hC hW in
/-- Localized evaluation is bijective on every test once representatives
descend with chunk support at the original index. The test is replaced
by its actual Bergner cofibrant resolution. -/
theorem presentedLocalizedEvaluation_bijective_of_indexRepresentatives
    (M : ProjectiveModel C T)
    (K₀ : SimplicialChunk U) (K : letI := M.model; SimplicialChunk (diagramsIn C U))
    (hSmall : letI := M.model; Small.{s} (bifibrantDiagrams C U).FullSubcategory)
    (hdesc : hasChunkRepresentativesAfterReplacement T R hT I J hI hJ C U) :
    letI := M.model
    letI := hSmall
    let P := bifibrantDiagrams C U
    let Q := bifibrantObjects U
    let hPQ : ∀ (G : P.FullSubcategory) (x : C), Q (G.obj.toEnrichedFunctor.obj x) :=
      fun G x ↦ ⟨G.property.1 x, ProjectiveModel.bifibrant_evaluation C T R M G.obj
        G.property.2.1 G.property.2.2 x⟩
    Function.Bijective (presentedLocalizedEvaluation C P Q hPQ D) := by
  let := M.model
  let := hSmall
  intro P Q hPQ
  refine ⟨presentedLocalizedEvaluation_injective_of_replacement T R hT M I J hI hJ
    hC hW K₀ K hSmall, ?_⟩
  intro z
  let D' : SmallSimplicialCategory.{s} := CofibrantObject.HoCat.resolutionObj D
  let p : D' ⟶ D := CofibrantObject.HoCat.pResolutionObj D
  let b := SimplicialCategoryProduct.map (𝟙 C) p
  have hp : bergnerWeakEquivalences p := hW ▸ mem_weakEquivalences p
  let : IsIso ((L).map p) := Localization.inverts L bergnerWeakEquivalences _ hp
  let : IsIso ((L).map b) := Localization.inverts L bergnerWeakEquivalences _
    (SimplicialCategoryProduct.map_bergnerWeakEquivalences _ _ (bergnerWeakEquivalences.id_mem _) hp)
  let N := projectiveModel (SimplicialCategoryProduct.obj C D') T R hT I J hI hJ
  have hdesc' := hasChunkRepresentativesAfterReplacement_product C T R hT I J hI hJ hC hW
    D' M N K hdesc
  obtain ⟨g, hg⟩ := presentedLocalizedEvaluation_surjective_of_descent
    T R hT M N I J hI hJ hC hW K₀ K hSmall hdesc' ((L).map b ≫ z)
  refine ⟨inv ((L).map p) ≫ g, (cancel_epi ((L).map b)).1 ?_⟩
  rw [← presentedLocalizedEvaluation_precomp, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
  exact hg

end

end HigherToposTheory.StrictSimplicialDiagrams
