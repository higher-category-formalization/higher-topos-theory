module

public import HigherToposTheory.Chapter3.EnrichedModel.GrothendieckHomotopyColimit
public import HigherToposTheory.Chapter3.EnrichedModel.TensorLocalizationProof
public import HigherToposTheory.Chapter1.HomotopyLeftKanExtension

/-!
# Tensoring with an enriched category preserves poset-indexed homotopy colimits

[HTT Theorem A.3.5.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=914), April 2017,
printed p. 896.

Let `S` be an excellent model category, `A` a partially ordered set and `D` an `S`-enriched
category. HTT Theorem A.3.5.15 states that `C ↦ C ⊗ D` commutes with `A`-indexed homotopy
colimits: if `p : A ⥤ Cat_S` is projectively cofibrant and `p' = (a ↦ p(a) ⊗ D)`, then the
canonical isomorphism `colim p' ≅ colim p ⊗ D` exhibits `colim p ⊗ D` as a homotopy colimit
of `p'`. Here this is the statement that the image
`(enrichedTensorRight D).mapCocone (colimit.cocone p)` of the colimit cocone, with legs
`ι_a ⊗ D : p(a) ⊗ D ⟶ colim p ⊗ D`, is a homotopy colimit cocone (`IsHomotopyColimit`).

The source proves it from Lemma A.3.5.13 and Lemma A.3.5.14, comparing `Groth(p')[W(p')⁻¹]`
with `Groth(p)[W(p)⁻¹] ⊗ D`. We follow that argument, with one change of bookkeeping. Instead
of the Grothendieck construction `Groth(p')` we use the `A`-filtration of `Groth(p) ⊗ D`
induced by that of `Groth(p)` (`EnrichedFiltration.tensor`).
Its stages are the `Groth(p)≤a ⊗ D` (`EnrichedFiltration.tensorStageMap`), and the family
`W(p)'` of the morphisms `w ⊗ id_d` lies in the stage of its target. So:

* Proposition A.3.5.10 makes `(Groth(p) ⊗ D)[W(p)'⁻¹]` a homotopy colimit of the diagram
  `a ↦ (Groth(p)≤a ⊗ D)[W(p)'_a⁻¹]`.
* Lemma A.3.5.14 for `Groth(p)≤a` and Lemma A.3.5.12 give pointwise weak equivalences
  `(Groth(p)≤a ⊗ D)[W(p)'_a⁻¹] ⟶ Groth(p)≤a[W(p)_a⁻¹] ⊗ D ⟶ p(a) ⊗ D`
  (`tensorLocalizedStageTrans`), so that diagram is weakly equivalent to `p'`.
* Lemma A.3.5.14 for `Groth(p)` gives the weak equivalence
  `(Groth(p) ⊗ D)[W(p)'⁻¹] ⟶ Groth(p)[W(p)⁻¹] ⊗ D`.
* Lemma A.3.5.13 and the projective cofibrancy of `p` show that the canonical map
  `Groth(p)[W(p)⁻¹] ⟶ colim p` is a weak equivalence (`grothLocalizationToColimit`), and
  tensoring with `D` preserves weak equivalences (`weakEquivalence_enrichedTensorRight_map`).

The comparison map of the homotopy colimit is the composite of these maps.

`IsExcellentModelCategory.isHomotopyColimit_tensorRight_of_tensorLocalizationLemma` derives the
theorem for every excellent `S` from the statement of Lemma A.3.5.14 (`TensorLocalizationLemma`)
for all attachments. That lemma is proved for every excellent `S` (`tensorLocalizationLemma`,
`Chapter3/EnrichedModel/TensorLocalizationProof`), which gives the theorem with only the printed
hypotheses (`IsExcellentModelCategory.isHomotopyColimit_tensorRight`). The case `S = sSet` with
the Kan model structure is `HigherToposTheory.Chapter4.KanTensorHomotopyColimit`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory.EnrichedModel

noncomputable section

universe w u

attribute [local instance] enrichedCategory

/-! ### The functor `C ↦ C ⊗ D` -/

section Tensor

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]

/-- The functor `C ↦ C ⊗ D` on enriched categories, `F ↦ F ⊗ id_D`. -/
abbrev enrichedTensorRight (D : EnrichedCat.{w,u,w} V) :
    EnrichedCat.{w,u,w} V ⥤ EnrichedCat.{w,u,w} V where
  obj C := tensorObj C D
  map F := tensorMap F (𝟙 D)
  map_id _ := EnrichedTensor.map_id V
  map_comp F G :=
    (congrArg (EnrichedTensor.map V (F.comp V G)) (Category.comp_id (𝟙 D)).symm).trans
      (EnrichedTensor.map_comp V F (𝟙 D) G (𝟙 D))

@[simp] theorem enrichedTensorRight_obj (D C : EnrichedCat.{w,u,w} V) :
    (enrichedTensorRight D).obj C = tensorObj C D := rfl

@[simp] theorem enrichedTensorRight_map (D : EnrichedCat.{w,u,w} V) {C C' : EnrichedCat.{w,u,w} V}
    (F : C ⟶ C') : (enrichedTensorRight D).map F = tensorMap F (𝟙 D) := rfl

/-- `C ↦ C ⊗ D` is functorial. -/
@[reassoc]
theorem tensorMap_comp_id {C C' C'' : EnrichedCat.{w,u,w} V} (F : C ⟶ C') (G : C' ⟶ C'')
    (D : EnrichedCat.{w,u,w} V) : tensorMap (F ≫ G) (𝟙 D) = tensorMap F (𝟙 D) ≫ tensorMap G (𝟙 D) :=
  (enrichedTensorRight D).map_comp F G

variable [ModelCategory V] [(weakEquivalences V).IsMonoidal]

/-- Tensoring with `D` preserves the weak equivalences of HTT Definition A.3.2.1: the maps
`Map(c, c') ⊗ Map(d, d') ⟶ Map(F c, F c') ⊗ Map(d, d')` are weak equivalences because weak
equivalences of `S` are stable under tensoring with an object, and every object `(c', d)` of
`h(C' ⊗ D)` is isomorphic to the image of `(c, d)` whenever `F c ≅ c'` in `hC'`. -/
theorem enrichedWeakEquivalences_enrichedTensorRight_map (D : EnrichedCat.{w,u,w} V)
    {C C' : EnrichedCat.{w,u,w} V} {F : C ⟶ C'} (hF : enrichedWeakEquivalences V F) :
    enrichedWeakEquivalences V ((enrichedTensorRight D).map F) := by
  refine ⟨fun x y ↦ ?_, ⟨fun y ↦ ?_⟩⟩
  · change WeakEquivalence (F.map x.1 y.1 ⊗ₘ 𝟙 _)
    rw [tensorHom_id, weakEquivalence_iff]
    exact MorphismProperty.IsMonoidal.whiskerRight _ ((weakEquivalence_iff _).1 (hF.1 _ _)) _
  · have hess : (forgetHo F).EssSurj := hF.2
    let q : tensorObj C' D :=
      ForgetEnrichment.to _ (C := TransportEnrichment (homotopyBase V) (tensorObj C' D)) y
    let c' : enrichedHo C' :=
      ForgetEnrichment.of _ (C := TransportEnrichment (homotopyBase V) C') q.1
    let c := (forgetHo F).objPreimage c'
    let k := (forgetHo F).objObjPreimageIso c'
    exact ⟨ForgetEnrichment.of _ (C := TransportEnrichment (homotopyBase V) (tensorObj C D))
      ⟨ForgetEnrichment.to _ (C := TransportEnrichment (homotopyBase V) C) c, q.2⟩,
      ⟨(forgetHo (tensorInl (C := C') q.2)).mapIso k⟩⟩

/-- Tensoring with `D` preserves weak equivalences, for any model structure on enriched
categories with the weak equivalences of HTT Definition A.3.2.1. -/
theorem weakEquivalence_enrichedTensorRight_map [ModelCategory (EnrichedCat.{w,u,w} V)]
    (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)
    (D : EnrichedCat.{w,u,w} V) {C C' : EnrichedCat.{w,u,w} V} (F : C ⟶ C')
    [hF : WeakEquivalence F] : WeakEquivalence (tensorMap F (𝟙 D)) := by
  rw [weakEquivalence_iff, hW] at *
  exact enrichedWeakEquivalences_enrichedTensorRight_map D hF

end Tensor

/-! ### The induced filtration of `C ⊗ D` -/

namespace EnrichedFiltration

section Filtration

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  {A : Type w} [PartialOrder A] {C : EnrichedCat.{w,u,w} V} (F : EnrichedFiltration A C)
  (D : EnrichedCat.{w,u,w} V)

/-- An `A`-filtration of `C` induces one of `C ⊗ D`, with `r(c, d) = r(c)`: the Hom object
`Map(c, c') ⊗ Map(d, d')` is initial when `Map(c, c')` is. -/
def tensor : EnrichedFiltration A (tensorObj C D) where
  rank x := F.rank (show EnrichedTensor C D from x).1
  isInitial_hom x y h := (F.isInitial_hom _ _ h).map fun hI ↦
    hI.isInitialObj (MonoidalCategory.tensorRight ((show EnrichedTensor C D from x).2 ⟶[V]
      (show EnrichedTensor C D from y).2))

/-- The identification `(C ⊗ D)≤a ≅ C≤a ⊗ D`, the identity on Hom objects. -/
def tensorStageMap (a : A) : (F.tensor D).stage a ⟶ tensorObj (F.stage a) D :=
  show EnrichedFunctor V ((F.tensor D).StageObj a) (EnrichedTensor (F.StageObj a) D) from
  { obj x := ⟨⟨x.1.1, x.2⟩, x.1.2⟩
    map _ _ := 𝟙 _
    map_id _ := Category.comp_id _
    map_comp _ _ _ := by
      refine (Category.comp_id _).trans ?_
      refine Eq.trans ?_ (congrArg (· ≫ _) (id_tensorHom_id _ _).symm)
      exact (Category.id_comp _).symm }

theorem tensorStageMap_surjective (a : A) : Function.Surjective (F.tensorStageMap D a).obj :=
  fun y ↦ ⟨(⟨⟨y.1.1, y.2⟩, y.1.2⟩ : (F.tensor D).StageObj a), rfl⟩

theorem enrichedWeakEquivalences_tensorStageMap [ModelCategory V]
    [(weakEquivalences V).IsMonoidal] (a : A) :
    enrichedWeakEquivalences V (F.tensorStageMap D a) :=
  enrichedWeakEquivalences_of_surjective _ _ (F.tensorStageMap_surjective D a) fun _ _ ↦
    (inferInstance : WeakEquivalence (𝟙 _))

@[reassoc]
theorem tensorStageMap_stageι (a : A) :
    F.tensorStageMap D a ≫ tensorMap (F.stageι a) (𝟙 D) = (F.tensor D).stageι a :=
  EnrichedFunctor.ext V (fun _ ↦ rfl) fun _ _ ↦ by
    change (𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫ 𝟙 _ = 𝟙 _
    rw [id_tensorHom_id, Category.comp_id, Category.comp_id]

@[reassoc]
theorem stageInclusion_tensorStageMap {a b : A} (h : a ≤ b) :
    (F.tensor D).stageInclusion h ≫ F.tensorStageMap D b =
      F.tensorStageMap D a ≫ tensorMap (F.stageInclusion h) (𝟙 D) :=
  EnrichedFunctor.ext V (fun _ ↦ rfl) fun _ _ ↦ by
    change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)
    rw [id_tensorHom_id, Category.comp_id, Category.comp_id]

end Filtration

section Family

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [HasPushouts (EnrichedCat.{w,u,w} V)]
  {A : Type w} [PartialOrder A] {C : EnrichedCat.{w,u,w} V} (F : EnrichedFiltration A C)
  (D : EnrichedCat.{w,u,w} V) {W : Type w} (ψ : W → (walkingArrow (𝟙_ V) ⟶ C))

omit [HasPushouts (EnrichedCat.{w,u,w} V)] in
/-- The family `W'` of the morphisms `w ⊗ id_d` lies in the stage of its target when `W` does. -/
theorem tensor_rank_tensorFamily
    (hψ : ∀ w, F.rank ((ψ w).obj arrowSource) ≤ F.rank ((ψ w).obj arrowTarget)) (q : W × D) :
    (F.tensor D).rank ((tensorFamily ψ D q).obj arrowSource) ≤
      (F.tensor D).rank ((tensorFamily ψ D q).obj arrowTarget) :=
  hψ q.1

/-- The members of `W'` in `(C ⊗ D)≤a` are the `w ⊗ id_d` with `w` in `C≤a`. -/
def tensorStageEquiv (a : A) :
    {q : W × D // (F.tensor D).MemStage (tensorFamily ψ D) a q} ≃
      {w : W // F.MemStage ψ a w} × D where
  toFun q := (⟨q.1.1, q.2⟩, q.1.2)
  invFun r := ⟨(r.1.1, r.2), r.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [HasPushouts (EnrichedCat.{w,u,w} V)] in
theorem stageFamily_tensorStageMap (a : A)
    (q : {q : W × D // (F.tensor D).MemStage (tensorFamily ψ D) a q}) :
    (F.tensor D).stageFamily (tensorFamily ψ D) a q ≫ F.tensorStageMap D a =
      tensorFamily (F.stageFamily ψ a) D (F.tensorStageEquiv D ψ a q) :=
  EnrichedFunctor.ext V (fun _ ↦ rfl) fun _ _ ↦ (Category.comp_id _).trans (Category.comp_id _)

end Family

/-! ### The localized stages of `C ⊗ D` -/

section Localized

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [HasCoproducts.{w} (EnrichedCat.{w,u,w} V)] [HasPushouts (EnrichedCat.{w,u,w} V)]
  {A : Type w} [PartialOrder A] {C : EnrichedCat.{w,u,w} V} (F : EnrichedFiltration A C)
  (D : EnrichedCat.{w,u,w} V) {E : EnrichedCat.{w,u,w} V} (j : walkingArrow (𝟙_ V) ⟶ E)
  {W : Type w} (ψ : W → (walkingArrow (𝟙_ V) ⟶ C))

omit [HasCoproducts.{w} (EnrichedCat.{w,u,w} V)] in
@[reassoc (attr := simp)]
theorem _root_.HigherToposTheory.EnrichedModel.enrichedLocalizationCell_tensorLocalizationMap
    (q : W × D) :
    enrichedLocalizationCell j (tensorFamily ψ D) q ≫ tensorLocalizationMap j ψ D =
      enrichedLocalizationCell j ψ q.1 ≫ tensorInl q.2 :=
  enrichedLocalizationCell_desc _ _ _ q

/-- The functor `(C ⊗ D)≤a[W'_a⁻¹] ⟶ C≤a[W_a⁻¹] ⊗ D`: the identification of the stages
followed by the canonical map of HTT Lemma A.3.5.14 for `C≤a`. -/
def tensorLocalizedStageMap (a : A) :
    (F.tensor D).localizedStage j (tensorFamily ψ D) a ⟶
      tensorObj (F.localizedStage j ψ a) D :=
  enrichedLocalizationEquivMap j _ (tensorFamily (F.stageFamily ψ a) D) (F.tensorStageMap D a)
      (F.tensorStageEquiv D ψ a) (F.stageFamily_tensorStageMap D ψ a) ≫
    tensorLocalizationMap j (F.stageFamily ψ a) D

omit [HasCoproducts.{w} (EnrichedCat.{w,u,w} V)] in
@[reassoc (attr := simp)]
theorem toEnrichedLocalization_tensorLocalizedStageMap (a : A) :
    toEnrichedLocalization j _ ≫ F.tensorLocalizedStageMap D j ψ a =
      F.tensorStageMap D a ≫ tensorMap (toEnrichedLocalization j _) (𝟙 D) := by
  erw [tensorLocalizedStageMap, toEnrichedLocalization_equivMap_assoc,
    toEnrichedLocalization_tensorLocalizationMap]

omit [HasCoproducts.{w} (EnrichedCat.{w,u,w} V)] in
@[reassoc (attr := simp)]
theorem enrichedLocalizationCell_tensorLocalizedStageMap (a : A)
    (q : {q : W × D // (F.tensor D).MemStage (tensorFamily ψ D) a q}) :
    enrichedLocalizationCell j _ q ≫ F.tensorLocalizedStageMap D j ψ a =
      enrichedLocalizationCell j (F.stageFamily ψ a) ⟨q.1.1, q.2⟩ ≫ tensorInl q.1.2 := by
  erw [tensorLocalizedStageMap, enrichedLocalizationCell_equivMap_assoc,
    enrichedLocalizationCell_tensorLocalizationMap]
  rfl

omit [HasCoproducts.{w} (EnrichedCat.{w,u,w} V)] in
theorem tensorLocalizedStageMap_naturality {a b : A} (h : a ≤ b) :
    (F.tensor D).localizedStageMap j (tensorFamily ψ D) h ≫ F.tensorLocalizedStageMap D j ψ b =
      F.tensorLocalizedStageMap D j ψ a ≫ tensorMap (F.localizedStageMap j ψ h) (𝟙 D) := by
  refine enrichedLocalization_hom_ext ?_ fun q ↦ ?_
  · erw [toEnrichedLocalization_localizedStageMap_assoc,
      toEnrichedLocalization_tensorLocalizedStageMap,
      toEnrichedLocalization_tensorLocalizedStageMap_assoc, ← tensorMap_comp_id,
      toEnrichedLocalization_localizedStageMap, tensorMap_comp_id,
      stageInclusion_tensorStageMap_assoc]
  · rw [enrichedLocalizationCell_localizedStageMap_assoc,
      enrichedLocalizationCell_tensorLocalizedStageMap,
      enrichedLocalizationCell_tensorLocalizedStageMap_assoc, tensorInl_tensorMap,
      enrichedLocalizationCell_localizedStageMap_assoc]

/-- The maps `(C ⊗ D)≤a[W'_a⁻¹] ⟶ C≤a[W_a⁻¹] ⊗ D` form a map of diagrams `χ_{W'} ⟶ χ_W ⊗ D`. -/
def tensorLocalizedStageTrans :
    (F.tensor D).localizedStageFunctor j (tensorFamily ψ D) ⟶
      F.localizedStageFunctor j ψ ⋙ enrichedTensorRight D where
  app a := F.tensorLocalizedStageMap D j ψ a
  naturality _ _ f := F.tensorLocalizedStageMap_naturality D j ψ f.le

omit [HasCoproducts.{w} (EnrichedCat.{w,u,w} V)] in
/-- The leg `(C ⊗ D)≤a[W'_a⁻¹] ⟶ (C ⊗ D)[W'⁻¹]` followed by the canonical map of HTT
Lemma A.3.5.14 is the map of the stages followed by the leg `C≤a[W_a⁻¹] ⟶ C[W⁻¹]` tensored
with `D`. -/
@[reassoc]
theorem localizedStageLeg_tensorLocalizationMap (a : A) :
    (F.tensor D).localizedStageLeg j (tensorFamily ψ D) a ≫ tensorLocalizationMap j ψ D =
      F.tensorLocalizedStageMap D j ψ a ≫ tensorMap (F.localizedStageLeg j ψ a) (𝟙 D) := by
  refine enrichedLocalization_hom_ext ?_ fun q ↦ ?_
  · erw [toEnrichedLocalization_localizedStageLeg_assoc,
      toEnrichedLocalization_tensorLocalizationMap,
      toEnrichedLocalization_tensorLocalizedStageMap_assoc, ← tensorMap_comp_id,
      toEnrichedLocalization_localizedStageLeg, tensorMap_comp_id, tensorStageMap_stageι_assoc]
  · rw [enrichedLocalizationCell_localizedStageLeg_assoc,
      enrichedLocalizationCell_tensorLocalizationMap,
      enrichedLocalizationCell_tensorLocalizedStageMap_assoc, tensorInl_tensorMap,
      enrichedLocalizationCell_localizedStageLeg_assoc]

end Localized

end EnrichedFiltration

/-! ### The canonical map `Groth(p)[W(p)⁻¹] ⟶ colim p` -/

section GrothColimit

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [HasCoproducts.{w} (EnrichedCat.{w,u,w} V)] [HasPushouts (EnrichedCat.{w,u,w} V)]
  {A : Type w} [PartialOrder A] (p : A ⥤ EnrichedCat.{w,u,w} V) [HasColimit p]
  {E : EnrichedCat.{w,u,w} V} {j : walkingArrow (𝟙_ V) ⟶ E}
  (e : E ⟶ walkingIsomorphism V) (he : j ≫ e = walkingArrowToIsomorphism V)

/-- The canonical map `Groth(p)[W(p)⁻¹] ⟶ colim p`. By HTT Remark A.3.5.8 the localized
Grothendieck construction is the colimit of `χ(p) = (a ↦ Groth(p)≤a[W(p)_a⁻¹])`, and the map is
induced by the maps `π̄_a : χ(p)(a) ⟶ p(a)` of HTT Definition A.3.5.11. -/
def grothLocalizationToColimit : enrichedLocalization j (grothW p) ⟶ colimit p :=
  ((grothFiltration p).isColimitLocalizedCocone j (grothW p) (rank_grothW_source_le p)).desc
    ((Cocone.precompose (grothProjTrans p j e he)).obj (colimit.cocone p))

omit [HasCoproducts.{w} (EnrichedCat.{w,u,w} V)] in
@[reassoc (attr := simp)]
theorem localizedStageLeg_grothLocalizationToColimit (a : A) :
    (grothFiltration p).localizedStageLeg j (grothW p) a ≫ grothLocalizationToColimit p e he =
      grothProjLocalized p e he a ≫ colimit.ι p a :=
  ((grothFiltration p).isColimitLocalizedCocone j (grothW p) (rank_grothW_source_le p)).fac _ a

end GrothColimit

/-! ### HTT Theorem A.3.5.15 -/

section Excellent

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]
  [SymmetricCategory V] [ModelCategory V] (h : IsExcellentModelCategory V)
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [(weakEquivalences V).IsMonoidal]

omit [MonoidalClosed V] in
/-- The model structure of HTT Proposition A.3.2.4 on `Cat_S` has a small set of generating
trivial cofibrations. -/
theorem IsExcellentModelCategory.enrichedModel_exists_trivialCofibrationGenerators :
    letI := h.enrichedModel
    ∃ (J : MorphismProperty (EnrichedCat.{w, u, w} V)) (_ : IsSmall.{w} J),
      trivialCofibrations (EnrichedCat.{w, u, w} V) = weakSaturation.{w} J :=
  h.exists_enrichedModel.choose_spec.2.2.2.1

omit [MonoidalClosed V] in
/-- For a projectively cofibrant diagram in `Cat_S`, the comparison map of every projectively
cofibrant replacement to the colimit is a weak equivalence. In particular the colimit cocone is
a homotopy colimit cocone. -/
theorem IsExcellentModelCategory.weakEquivalence_comparison_colimitCocone :
    letI := h.enrichedModel
    haveI := h.hasColimitsOfSize_enrichedCat
    ∀ {J : Type w} [SmallCategory J] (p : J ⥤ EnrichedCat.{w, u, w} V),
      IsProjectivelyCofibrant p → ∀ R : ProjectiveCofibrantReplacement p,
        WeakEquivalence (R.comparison (colimit.cocone p)) := by
  let := h.enrichedModel
  have := h.hasColimitsOfSize_enrichedCat
  intro J _ p hp R
  have := h.isLocallyPresentable
  have := h.preservesColimits_tensorLeft
  have := h.preservesColimits_tensorRight
  have : IsLocallyPresentable.{w} (EnrichedCat.{w, u, w} V) :=
    EnrichedCocompleteness.locallyPresentable
  obtain ⟨I, S, T, k, _, _, hI, _⟩ := h.exists_generators
  obtain ⟨P, _, hP⟩ := h.enrichedModel_exists_trivialCofibrationGenerators
  have hC : cofibrations (EnrichedCat.{w, u, w} V) =
      weakSaturation.{w} (ofHoms (enrichedGenerator.{w, w, u} S T k)) :=
    h.enrichedModel_cofibrations.trans (weakSaturation_eq_enrichedCofibrations k hI).symm
  have hI' : (ofHoms (enrichedGenerator.{w, w, u} S T k)).rlp =
      trivialFibrations (EnrichedCat.{w, u, w} V) := by
    rw [← rlp_weakSaturation.{w}, ← hC, cofibrations_rlp]
  have hP' : P.rlp = fibrations (EnrichedCat.{w, u, w} V) := by
    rw [← rlp_weakSaturation.{w}, ← hP, trivialCofibrations_rlp]
  let R₀ : ProjectiveCofibrantReplacement p :=
    ⟨p, 𝟙 p, (diagramWeakEquivalences_iff _).2 fun x ↦ by
      change WeakEquivalence (𝟙 (p.obj x)); infer_instance, hp⟩
  have h₀ : R₀.comparison (colimit.cocone p) = 𝟙 _ :=
    colimit.hom_ext fun x ↦ by
      rw [R₀.ι_comparison, Category.comp_id]
      exact Category.id_comp _
  refine (isHomotopyColimit_iff_of_projectiveReplacement hI' hP' _ R).1 ⟨R₀, ?_⟩
  rw [h₀]
  infer_instance

/-- For a projectively cofibrant diagram `p : A ⥤ Cat_S` indexed by a partially ordered set,
the canonical map `Groth(p)[W(p)⁻¹] ⟶ colim p` is a weak equivalence. This combines HTT
Lemma A.3.5.13 with the projective cofibrancy of `p`. -/
theorem IsExcellentModelCategory.weakEquivalence_grothLocalizationToColimit :
    letI := h.enrichedModel
    haveI := h.hasColimitsOfSize_enrichedCat
    ∀ {A : Type w} [PartialOrder A] (p : A ⥤ EnrichedCat.{w, u, w} V),
      IsProjectivelyCofibrant p →
      ∀ {E : EnrichedCat.{w, u, w} V} (j : walkingArrow (𝟙_ V) ⟶ E)
        (e : E ⟶ walkingIsomorphism V) (he : j ≫ e = walkingArrowToIsomorphism V)
        [Cofibration j] [WeakEquivalence e],
        WeakEquivalence (grothLocalizationToColimit p e he) := by
  let := h.enrichedModel
  have := h.hasColimitsOfSize_enrichedCat
  intro A _ p hp E j e he _ _
  show WeakEquivalence (grothLocalizationToColimit p e he)
  obtain ⟨Q₀, hQ₀, -⟩ := h.grothLocalization_homotopyColimit p j e he
  let R₀ := Q₀.postcomp (grothProjTrans p j e he)
    (diagramWeakEquivalences_grothProjTrans e he (h.weakEquivalence_grothProjLocalized p j e he))
  have hR := h.weakEquivalence_comparison_colimitCocone p hp R₀
  have hfac : Q₀.comparison ((grothFiltration p).localizedCocone j (grothW p)) ≫
      grothLocalizationToColimit p e he = R₀.comparison (colimit.cocone p) :=
    colimit.hom_ext fun a ↦ by
      erw [Q₀.ι_comparison_assoc, R₀.ι_comparison, ProjectiveCofibrantReplacement.postcomp_hom,
        NatTrans.comp_app, Category.assoc]
      exact congrArg (Q₀.hom.app a ≫ ·) (localizedStageLeg_grothLocalizationToColimit p e he a)
  rw [← hfac] at hR
  exact (weakEquivalence_iff _).2
    ((weakEquivalences _).of_precomp _ _ ((weakEquivalence_iff _).1 hQ₀) hR.mem)

/-- **HTT Theorem A.3.5.15, from HTT Lemma A.3.5.14.** Let `S` be an excellent model category and
assume the statement of HTT Lemma A.3.5.14 (`TensorLocalizationLemma`) for every attachment of the
walking arrow. Let `A` be a partially ordered set, `p : A ⥤ Cat_S` a projectively cofibrant
diagram and `D` an `S`-enriched category. Then the cocone with legs
`ι_a ⊗ D : p(a) ⊗ D ⟶ colim p ⊗ D` exhibits `colim p ⊗ D` as a homotopy colimit of the diagram
`a ↦ p(a) ⊗ D`. -/
theorem IsExcellentModelCategory.isHomotopyColimit_tensorRight_of_tensorLocalizationLemma :
    letI := h.enrichedModel
    haveI := h.hasColimitsOfSize_enrichedCat
    (∀ {E : EnrichedCat.{w, u, w} V} (j : walkingArrow (𝟙_ V) ⟶ E),
      TensorLocalizationLemma V j) →
    ∀ {A : Type w} [PartialOrder A] (p : A ⥤ EnrichedCat.{w, u, w} V),
      IsProjectivelyCofibrant p → ∀ D : EnrichedCat.{w, u, w} V,
        IsHomotopyColimit ((enrichedTensorRight D).mapCocone (colimit.cocone p)) := by
  let := h.enrichedModel
  have := h.hasColimitsOfSize_enrichedCat
  intro h14 A _ p hp D
  show IsHomotopyColimit ((enrichedTensorRight D).mapCocone (colimit.cocone p))
  have := h.isLocallyPresentable
  have := h.preservesColimits_tensorLeft
  have := h.preservesColimits_tensorRight
  have := h.allCofibrant (𝟙_ V)
  obtain ⟨I, S, T, k, _, _, hI, _⟩ := h.exists_generators
  have hC := h.enrichedModel_cofibrations.trans (weakSaturation_eq_enrichedCofibrations k hI).symm
  have hW := h.enrichedModel_weakEquivalences
  have hProper := h.enrichedModel_isLeftProper
  -- The factorization `[1]_S ⟶ E ⟶ [1]_S^≃` of HTT Notation A.3.5.1.
  let fd := factorizationData (cofibrations (EnrichedCat.{w, u, w} V))
    (trivialFibrations (EnrichedCat.{w, u, w} V)) (walkingArrowToIsomorphism V)
  have : Cofibration fd.i := (cofibration_iff _).2 fd.hi
  have : WeakEquivalence fd.p := (weakEquivalence_iff _).2 fd.hp.2
  have h14' := h14 fd.i ‹_› fd.p ‹_› fd.fac
  let F := grothFiltration p
  -- HTT Proposition A.3.5.10 for the induced filtration of `Groth(p) ⊗ D`.
  obtain ⟨Q, hQ⟩ := FilteredResolution.isHomotopyColimit_localizedCocone k hI hC (F.tensor D)
    (tensorFamily (grothW p) D) (F.tensor_rank_tensorFamily D _ (rank_grothW_source_le p)) fd.i
    hW hProper
  -- HTT Lemma A.3.5.14 for the stages and HTT Lemma A.3.5.12.
  let ρ := F.tensorLocalizedStageTrans D fd.i (grothW p) ≫
    Functor.whiskerRight (grothProjTrans p fd.i fd.p fd.fac) (enrichedTensorRight D)
  have hρ : diagramWeakEquivalences A (EnrichedCat.{w, u, w} V) ρ :=
    (diagramWeakEquivalences_iff _).2 fun a ↦ by
      have h₁ : enrichedWeakEquivalences V (F.tensorStageMap D a) :=
        F.enrichedWeakEquivalences_tensorStageMap D a
      have : WeakEquivalence (F.tensorStageMap D a) := by
        rw [weakEquivalence_iff, hW]
        exact h₁
      have h₂ := weakEquivalence_enrichedLocalizationEquivMap fd.i _ _ _ _
        (F.stageFamily_tensorStageMap D (grothW p) a) hProper
      have h₃ := h14' (F.stage a) D _ (F.stageFamily (grothW p) a)
      have h₄ := weakEquivalence_enrichedTensorRight_map hW D (grothProjLocalized p fd.p fd.fac a)
        (hF := h.weakEquivalence_grothProjLocalized p fd.i fd.p fd.fac a)
      change WeakEquivalence ((_ ≫ _) ≫ tensorMap (grothProjLocalized p fd.p fd.fac a) (𝟙 D))
      exact (weakEquivalence_iff _).2 ((weakEquivalences _).comp_mem _ _
        ((weakEquivalences _).comp_mem _ _ h₂.mem h₃.mem) h₄.mem)
  refine ⟨Q.postcomp ρ hρ, ?_⟩
  -- HTT Lemma A.3.5.14 for `Groth(p)`, and Lemma A.3.5.13 with the cofibrancy of `p`.
  have h₅ := weakEquivalence_enrichedTensorRight_map hW D (grothLocalizationToColimit p fd.p fd.fac)
    (hF := h.weakEquivalence_grothLocalizationToColimit p hp fd.i fd.p fd.fac)
  have h₆ := h14' (groth p) D _ (grothW p)
  have hfac : (Q.postcomp ρ hρ).comparison
      ((enrichedTensorRight D).mapCocone (colimit.cocone p)) =
      Q.comparison ((F.tensor D).localizedCocone fd.i (tensorFamily (grothW p) D)) ≫
        tensorLocalizationMap fd.i (grothW p) D ≫
          tensorMap (grothLocalizationToColimit p fd.p fd.fac) (𝟙 D) := by
    refine colimit.hom_ext fun a ↦ ?_
    erw [ProjectiveCofibrantReplacement.ι_comparison, Q.ι_comparison_assoc,
      ProjectiveCofibrantReplacement.postcomp_hom, NatTrans.comp_app, Category.assoc]
    refine congrArg (Q.hom.app a ≫ ·) ?_
    change (F.tensorLocalizedStageMap D fd.i (grothW p) a ≫
        tensorMap (grothProjLocalized p fd.p fd.fac a) (𝟙 D)) ≫ tensorMap (colimit.ι p a) (𝟙 D) =
      (F.tensor D).localizedStageLeg fd.i (tensorFamily (grothW p) D) a ≫
        tensorLocalizationMap fd.i (grothW p) D ≫
          tensorMap (grothLocalizationToColimit p fd.p fd.fac) (𝟙 D)
    rw [F.localizedStageLeg_tensorLocalizationMap_assoc, Category.assoc, ← tensorMap_comp_id,
      ← tensorMap_comp_id, localizedStageLeg_grothLocalizationToColimit]
  rw [hfac]
  exact (weakEquivalence_iff _).2 ((weakEquivalences _).comp_mem _ _ hQ.mem
    ((weakEquivalences _).comp_mem _ _ h₆.mem h₅.mem))

end Excellent

section Headline

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]
  [ModelCategory V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [(weakEquivalences V).IsMonoidal]

/-- **HTT Theorem A.3.5.15.** Let `S` be an excellent model category, `A` a partially ordered
set, `p : A ⥤ Cat_S` a projectively cofibrant diagram and `D` an `S`-enriched category. Then the
cocone with legs `ι_a ⊗ D : p(a) ⊗ D ⟶ colim p ⊗ D` exhibits `colim p ⊗ D` as a homotopy colimit
of the diagram `p' = (a ↦ p(a) ⊗ D)`.

The instance arguments are those needed to state the theorem (for the model structure of
Proposition A.3.2.4); they follow from the excellence of `S`. HTT Lemma A.3.5.14 is
`tensorLocalizationLemma`. -/
theorem IsExcellentModelCategory.isHomotopyColimit_tensorRight (h : IsExcellentModelCategory V)
    {A : Type w} [PartialOrder A] (p : A ⥤ EnrichedCat.{w, u, w} V) :
    letI := h.enrichedModel
    haveI := h.hasColimitsOfSize_enrichedCat
    IsProjectivelyCofibrant p → ∀ D : EnrichedCat.{w, u, w} V,
      IsHomotopyColimit ((enrichedTensorRight D).mapCocone (colimit.cocone p)) := by
  have := h.isMonoidalModelCategory
  let : MonoidalClosed V := ((monoidalClosed_iff_tensorLeft_isLeftAdjoint V).2
    IsMonoidalModelCategory.tensorLeft_isLeftAdjoint).some
  exact h.isHomotopyColimit_tensorRight_of_tensorLocalizationLemma
    (fun j ↦ tensorLocalizationLemma h j) p

end Headline

end

end HigherToposTheory.EnrichedModel
