module

public import HigherToposTheory.Chapter3.EnrichedModel.TensorLocalizationReduction
public import HigherToposTheory.Chapter3.EnrichedModel.EvaluationClasses
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedQuillenEquivalences
public import HigherToposTheory.Chapter3.EnrichedModel.ChunkReplacement
public import HigherToposTheory.Chapter3.EnrichedModel.FullyFaithfulClasses

/-!
# HTT Lemma A.3.5.14

[HTT Lemma A.3.5.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=914), April 2017,
printed p. 896.

Let `S` be an excellent model category, `C` and `D` small `S`-enriched categories, `W` a family
of morphisms of `C` and `W'` the family of the morphisms `w ⊗ id_d` of `C ⊗ D`. Then the canonical
map `(C ⊗ D)[W'⁻¹] ⟶ C[W⁻¹] ⊗ D` is a weak equivalence (`weakEquivalence_tensorLocalizationMap`,
`tensorLocalizationLemma`). As in the rest of Section A.3.5, the localization attaches the walking
arrow along a cofibration `i : [1]_S ⟶ E` followed by a weak equivalence `E ⟶ [1]_S^≃`
(`TensorLocalizationLemma`).

By `weakEquivalence_tensorLocalizationMap_iff` (the first step of the printed proof, with
Proposition A.3.5.5) it suffices to show, for every small `S`-enriched category `A`, that
composition with `C ⊗ D → C[W⁻¹] ⊗ D` is an injection
`Hom_{hCat_S}(C[W⁻¹] ⊗ D, A) → Hom_{hCat_S}(C ⊗ D, A)` onto the maps inverting `W'`
(`TensorLocalizationTest`). We follow the printed chain of bijections
`Hom(C[W⁻¹] ⊗ D, 𝒜°) ≃ Hom(C[W⁻¹], (𝒜^D)°) ≃ Hom^W(C, (𝒜^D)°) ≃ Hom^{W'}(C ⊗ D, 𝒜°)`.

* Lemma A.3.4.6 and Lemma A.3.4.15 embed `A` in the fibrant-cofibrant part `V°` of a chunk `V` of
  a combinatorial `S`-enriched model category `𝒜` (`exists_chunkEmbedding`); by Corollary
  A.3.4.11 (`fullyFaithful_classes`) maps to `A` are the maps to `𝒜°` whose induced functor has
  essential image in that of `A`.
* `Hom_{hCat_S}(-, 𝒜°)` is `BifibrantHom`. Proposition A.3.5.5 holds for it
  (`bifibrantHom_precomp_localization_injective`, `bifibrantHom_precomp_localization_exists`).
* Proposition A.3.4.13 (`EvaluationMap.bijective_compEvaluation`) identifies maps `X → (𝒜^D)°`
  with maps `D ⊗ X → 𝒜°`; the swap `X ⊗ D ≅ D ⊗ X` is `tensorSwapIso`, given by the symmetry of
  `S`.
* Every object of `h(C[W⁻¹])` comes from `hC` (`essSurj_forgetHo_toEnrichedLocalization`), so the
  essential image condition of Corollary A.3.4.11 passes from `C ⊗ D` to `C[W⁻¹] ⊗ D`.
* The step `Hom^W(C, (𝒜^D)°) ≃ Hom^{W'}(C ⊗ D, 𝒜°)`, in the direction needed, is
  `evaluationReflectsInverting`: a morphism of `h(𝒜^D)°` is invertible when all its evaluations
  are, since weak equivalences of projective diagrams are detected componentwise
  (`isIso_of_forall_evaluation`).

The instance arguments on `S` are those of the formulation of Propositions A.3.4.12 and A.3.4.13
(`Chapter3/EnrichedModel/EvaluationClasses`); in `weakEquivalence_tensorLocalizationMap` and
`tensorLocalizationLemma` all but those needed to state the lemma are derived from the excellence
of `S`, and so are the inputs of Proposition A.3.5.5 (left properness, the invertibility
hypothesis and the cofibrancy of the walking arrow, `isCofibrant_walkingArrow`).
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory BraidedCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory.EnrichedFunctorCategory

universe w u b

namespace HigherToposTheory.EnrichedModel

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] enrichedCategory

/-! ### Induced functors and fully faithful enriched functors -/

section General

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [ModelCategory V]
  [(weakEquivalences V).IsMonoidal]

/-- An enriched functor inducing weak equivalences on mapping objects induces a fully faithful
functor of homotopy categories. -/
def forgetHoFullyFaithful {C D : EnrichedCat.{w,u,w} V} (F : C ⟶ D)
    (hF : ∀ x y, WeakEquivalence (F.map x y)) : (forgetHo F).FullyFaithful :=
  underlyingFullyFaithful (transport (homotopyBase V) F)
    (fun x y ↦ Localization.inverts (weakEquivalences V).Q (weakEquivalences V) _
      ((weakEquivalence_iff _).1 (hF x y)))

variable [ModelCategory (EnrichedCat.{w,u,w} V)]
  (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)

/-- Postcomposition with the class of an enriched functor which is fully faithful (on mapping
objects) does not change whether the induced functor carries a morphism to an isomorphism. -/
theorem isIso_inducedHoFunctor_comp_map_iff_of_map {X A A' : EnrichedCat.{w,u,w} V}
    (φ : (toHoEnrichedCat V).obj X ⟶ (toHoEnrichedCat V).obj A) (f : A ⟶ A')
    (hf : ∀ x y, WeakEquivalence (f.map x y)) {x y : enrichedHo X} (m : x ⟶ y) :
    IsIso ((inducedHoFunctor hW (φ ≫ (toHoEnrichedCat V).map f)).map m) ↔
      IsIso ((inducedHoFunctor hW φ).map m) := by
  obtain ⟨a⟩ := inducedHoFunctor_comp hW φ ((toHoEnrichedCat V).map f)
  obtain ⟨b⟩ := inducedHoFunctor_map hW f
  have ff := forgetHoFullyFaithful f hf
  have := ff.full
  have := ff.faithful
  rw [NatIso.isIso_map_iff (a ≪≫ Functor.isoWhiskerLeft _ b) m, Functor.comp_map]
  exact ⟨fun _ ↦ isIso_of_reflects_iso _ (forgetHo f), fun _ ↦ inferInstance⟩

/-- Postcomposition with the class of an enriched functor `G`. -/
theorem isIso_inducedHoFunctor_comp_forgetHo_iff {X A A' : EnrichedCat.{w,u,w} V}
    (φ : (toHoEnrichedCat V).obj X ⟶ (toHoEnrichedCat V).obj A) (G : A ⟶ A')
    {x y : enrichedHo X} (m : x ⟶ y) :
    IsIso ((inducedHoFunctor hW (φ ≫ (toHoEnrichedCat V).map G)).map m) ↔
      IsIso ((forgetHo G).map ((inducedHoFunctor hW φ).map m)) := by
  obtain ⟨a⟩ := inducedHoFunctor_comp hW φ ((toHoEnrichedCat V).map G)
  obtain ⟨b⟩ := inducedHoFunctor_map hW G
  rw [NatIso.isIso_map_iff (a ≪≫ Functor.isoWhiskerLeft _ b) m, Functor.comp_map]

variable [HasInitial V] [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)] in
/-- Precomposition with the class of an enriched functor `f` moves the test edge along `f`. -/
theorem isIso_inducedHoFunctor_map_comp_iff {X' X A : EnrichedCat.{w,u,w} V} (f : X' ⟶ X)
    (φ : (toHoEnrichedCat V).obj X ⟶ (toHoEnrichedCat V).obj A)
    (k : walkingArrow (𝟙_ V) ⟶ X') :
    IsIso ((inducedHoFunctor hW ((toHoEnrichedCat V).map f ≫ φ)).map
        (localizedClassifiedEdge k)) ↔
      IsIso ((inducedHoFunctor hW φ).map (localizedClassifiedEdge (k ≫ f))) := by
  obtain ⟨a⟩ := inducedHoFunctor_comp hW ((toHoEnrichedCat V).map f) φ
  obtain ⟨b⟩ := inducedHoFunctor_map hW f
  rw [NatIso.isIso_map_iff (a ≪≫ Functor.isoWhiskerRight b _), Functor.comp_map,
    localizedClassifiedEdge_comp]

end General

/-! ### Swapping the factors of `X ⊗ D` -/

section Swap

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]

/-- The braiding of `S` is compatible with the middle-four interchange `tensorμ`. -/
@[reassoc]
theorem tensorμ_braiding (X₁ X₂ Y₁ Y₂ : V) :
    tensorμ X₁ X₂ Y₁ Y₂ ≫ (β_ (X₁ ⊗ Y₁) (X₂ ⊗ Y₂)).hom =
      ((β_ X₁ X₂).hom ⊗ₘ (β_ Y₁ Y₂).hom) ≫ tensorμ X₂ X₁ Y₂ Y₁ := by
  simp [tensorμ, SymmetricCategory.braiding_swap_eq_inv_braiding Y₁ X₂, tensorHom_def]

variable (X D : EnrichedCat.{w,u,w} V)

/-- `X ⊗ D ⟶ D ⊗ X`, swapping the factors with the braiding. -/
def tensorSwap : tensorObj X D ⟶ tensorObj D X where
  obj p := ⟨p.2, p.1⟩
  map p q := (β_ _ _).hom
  map_id p := by
    change ((λ_ (𝟙_ V)).inv ≫ (eId V p.1 ⊗ₘ eId V p.2)) ≫ (β_ _ _).hom =
      (λ_ (𝟙_ V)).inv ≫ (eId V p.2 ⊗ₘ eId V p.1)
    rw [Category.assoc, BraidedCategory.braiding_naturality, ← Category.assoc]
    congr 1
    simp [unitors_inv_equal]
  map_comp p q r := by
    change (tensorμ _ _ _ _ ≫ (eComp V p.1 q.1 r.1 ⊗ₘ eComp V p.2 q.2 r.2)) ≫ (β_ _ _).hom =
      ((β_ _ _).hom ⊗ₘ (β_ _ _).hom) ≫ tensorμ _ _ _ _ ≫
        (eComp V p.2 q.2 r.2 ⊗ₘ eComp V p.1 q.1 r.1)
    rw [Category.assoc, BraidedCategory.braiding_naturality, tensorμ_braiding_assoc]

/-- `D ⊗ X ⟶ X ⊗ D`, swapping the factors. -/
def tensorSwapInv : tensorObj D X ⟶ tensorObj X D :=
  tensorSwap D X

@[reassoc (attr := simp)]
theorem tensorSwap_tensorSwapInv : tensorSwap X D ≫ tensorSwapInv X D = 𝟙 _ :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ by
    change ((β_ _ _).hom ≫ (β_ _ _).hom) ≫ 𝟙 _ = 𝟙 _
    rw [Category.comp_id, SymmetricCategory.symmetry]

@[reassoc (attr := simp)]
theorem tensorSwapInv_tensorSwap : tensorSwapInv X D ≫ tensorSwap X D = 𝟙 _ :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ by
    change ((β_ _ _).hom ≫ (β_ _ _).hom) ≫ 𝟙 _ = 𝟙 _
    rw [Category.comp_id, SymmetricCategory.symmetry]

/-- The swap `X ⊗ D ≅ D ⊗ X`. -/
@[simps]
def tensorSwapIso : tensorObj X D ≅ tensorObj D X where
  hom := tensorSwap X D
  inv := tensorSwapInv X D

variable {X D} in
/-- The swap is natural in the first factor. -/
@[reassoc]
theorem tensorMap_tensorSwap {X' : EnrichedCat.{w,u,w} V} (F : X ⟶ X') :
    tensorMap F (𝟙 D) ≫ tensorSwap X' D = tensorSwap X D ≫ tensorMap (𝟙 D) F :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ by
    change ((F.map _ _ ⊗ₘ 𝟙 _) ≫ (β_ _ _).hom) ≫ 𝟙 _ = (β_ _ _).hom ≫ (𝟙 _ ⊗ₘ F.map _ _)
    rw [Category.comp_id, BraidedCategory.braiding_naturality]

variable {X D} in
/-- The factorization of `F ⊗ D` through the swaps. -/
theorem tensorMap_eq_tensorSwap {X' : EnrichedCat.{w,u,w} V} (F : X ⟶ X') :
    tensorMap F (𝟙 D) = tensorSwap X D ≫ tensorMap (𝟙 D) F ≫ tensorSwapInv X' D := by
  rw [← tensorMap_tensorSwap_assoc, tensorSwap_tensorSwapInv, Category.comp_id]

/-- The slice `X ⟶ D ⊗ X`, `x ↦ (d, x)`. -/
def productSlice {D : EnrichedCat.{w,u,w} V} (X : EnrichedCat.{w,u,w} V) (d : D) :
    X ⟶ tensorObj D X :=
  EnrichedTensor.inr V d

variable {X D} in
theorem productSlice_tensorSwapInv (d : D) :
    productSlice X d ≫ tensorSwapInv X D = tensorInl d :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ by
    change (((λ_ _).inv ≫ (eId V d ⊗ₘ 𝟙 _)) ≫ (β_ _ _).hom) ≫ 𝟙 _ =
      (ρ_ _).inv ≫ (𝟙 _ ⊗ₘ eId V d)
    rw [Category.comp_id, Category.assoc, BraidedCategory.braiding_naturality,
      ← Category.assoc, braiding_tensorUnit_left, Iso.inv_hom_id_assoc]

variable {X D} in
theorem tensorInl_tensorSwap (d : D) : tensorInl d ≫ tensorSwap X D = productSlice X d := by
  rw [← productSlice_tensorSwapInv, Category.assoc, tensorSwapInv_tensorSwap, Category.comp_id]

variable {D} in
/-- The slices `X ⟶ D ⊗ X` are natural in `X`. -/
theorem productSlice_naturality {X Y : EnrichedCat.{w,u,w} V} (f : X ⟶ Y) (d : D) :
    productSlice X d ≫ tensorMap (𝟙 D) f = f ≫ productSlice Y d := by
  rw [← tensorInl_tensorSwap, ← tensorInl_tensorSwap, Category.assoc, ← tensorMap_tensorSwap,
    ← Category.assoc, tensorInl_tensorMap, Category.assoc]

end Swap

/-! ### Full enriched subcategories -/

section FullSub

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  {X : EnrichedCat.{w,u,w} V} (P : X → Prop)

/-- The enrichment of the full subcategory on the objects satisfying `P`. -/
@[instance_reducible]
def fullSubEnrichment : EnrichedCategory V {x // P x} where
  Hom x y := (x.1 ⟶[V] y.1)
  id x := eId V x.1
  comp x y z := eComp V x.1 y.1 z.1
  id_comp x y := e_id_comp V x.1 y.1
  comp_id x y := e_comp_id V x.1 y.1
  assoc x y z t := e_assoc V x.1 y.1 z.1 t.1

/-- The full subcategory on the objects satisfying `P`. -/
def fullSub : EnrichedCat.{w,u,w} V :=
  letI := fullSubEnrichment P
  EnrichedCat.of V {x // P x}

/-- The inclusion of the full subcategory. -/
def fullSubι : fullSub P ⟶ X where
  obj x := x.1
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp _ _ _ := by
    change eComp V _ _ _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp V _ _ _
    rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]

variable {P}

/-- An enriched functor with values satisfying `P` factors through the full subcategory. -/
def fullSubLift {Y : EnrichedCat.{w,u,w} V} (F : Y ⟶ X) (hF : ∀ y, P (F.obj y)) :
    Y ⟶ fullSub P where
  obj y := ⟨F.obj y, hF y⟩
  map := F.map
  map_id := F.map_id
  map_comp := F.map_comp

@[reassoc (attr := simp)]
theorem fullSubLift_ι {Y : EnrichedCat.{w,u,w} V} (F : Y ⟶ X) (hF : ∀ y, P (F.obj y)) :
    fullSubLift F hF ≫ fullSubι P = F :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ by
    change (F.map _ _ ≫ 𝟙 _) ≫ 𝟙 _ = F.map _ _
    rw [Category.comp_id, Category.comp_id]

theorem fullSubLift_congr {Y : EnrichedCat.{w,u,w} V} {F G : Y ⟶ X} (h : F = G)
    (hF : ∀ y, P (F.obj y)) (hG : ∀ y, P (G.obj y)) : fullSubLift F hF = fullSubLift G hG := by
  subst h
  rfl

end FullSub

/-! ### The objects of `C[W⁻¹]` -/

section EssSurj

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [ModelCategory V]
  [(weakEquivalences V).IsMonoidal] [ModelCategory (EnrichedCat.{w,u,w} V)]
  (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  {E : EnrichedCat.{w,u,w} V} (i : walkingArrow (𝟙_ V) ⟶ E)
  (e : E ⟶ walkingIsomorphism V) (he : i ≫ e = walkingArrowToIsomorphism V)
  [WeakEquivalence e]
  {C : EnrichedCat.{w,u,w} V} {W : Type w} (ψ : W → (walkingArrow (𝟙_ V) ⟶ C))

include hW he in
/-- Every object of `E` is isomorphic in `hE` to one of the two endpoints of `i`. -/
theorem exists_iso_endpoint (y : E) : ∃ a : walkingArrow (𝟙_ V),
    Nonempty ((ForgetEnrichment.of _ (C := TransportEnrichment (homotopyBase V) E) y :
      enrichedHo E) ≅ ForgetEnrichment.of _ (i.obj a)) := by
  have : (forgetHo e).IsEquivalence :=
    isEquivalence_forgetHo e (hW ▸ (weakEquivalence_iff e).1 inferInstance)
  have hobj (a : walkingArrow (𝟙_ V)) :
      e.obj (i.obj a) = (walkingArrowToIsomorphism V).obj a :=
    congrArg (fun F : walkingArrow (𝟙_ V) ⟶ walkingIsomorphism V ↦ F.obj a) he
  have key (a : walkingArrow (𝟙_ V)) (h : e.obj y = e.obj (i.obj a)) :
      Nonempty ((ForgetEnrichment.of _ (C := TransportEnrichment (homotopyBase V) E) y :
        enrichedHo E) ≅ ForgetEnrichment.of _ (i.obj a)) :=
    ⟨(forgetHo e).preimageIso (eqToIso (congrArg (ForgetEnrichment.of _
      (C := TransportEnrichment (homotopyBase V) (walkingIsomorphism V))) h))⟩
  cases hy : e.obj y with
  | source => exact ⟨WalkingArrow.Obj.source, key _ (hy.trans (hobj WalkingArrow.Obj.source).symm)⟩
  | target => exact ⟨WalkingArrow.Obj.target, key _ (hy.trans (hobj WalkingArrow.Obj.target).symm)⟩

variable [HasPushouts (EnrichedCat.{w,u,w} V)]

include hW he in
/-- Every object of `h(C[W⁻¹])` is isomorphic to an object of `hC`. -/
theorem essSurj_forgetHo_toEnrichedLocalization :
    (forgetHo (toEnrichedLocalization i ψ)).EssSurj := by
  let j := toEnrichedLocalization i ψ
  let P : enrichedLocalization i ψ → Prop := fun x ↦ ∃ c : C,
    Nonempty ((forgetHo j).obj (ForgetEnrichment.of _
      (C := TransportEnrichment (homotopyBase V) C) c) ≅
      ForgetEnrichment.of _ (C := TransportEnrichment (homotopyBase V)
        (enrichedLocalization i ψ)) x)
  have hj (c : C) : P (j.obj c) := ⟨c, ⟨Iso.refl _⟩⟩
  have hcell (w : W) (y : E) : P ((enrichedLocalizationCell i ψ w).obj y) := by
    obtain ⟨a, ⟨k⟩⟩ := exists_iso_endpoint hW i e he y
    have h : (enrichedLocalizationCell i ψ w).obj (i.obj a) = j.obj ((ψ w).obj a) :=
      congrArg (fun F : walkingArrow (𝟙_ V) ⟶ enrichedLocalization i ψ ↦ F.obj a)
        (enrichedLocalizationCell_condition i ψ w)
    exact ⟨(ψ w).obj a, ⟨eqToIso (congrArg (ForgetEnrichment.of _
      (C := TransportEnrichment (homotopyBase V) (enrichedLocalization i ψ))) h.symm) ≪≫
        ((forgetHo (enrichedLocalizationCell i ψ w)).mapIso k).symm⟩⟩
  let s₀ : enrichedLocalization i ψ ⟶ fullSub P :=
    enrichedLocalizationDesc (fullSubLift j hj)
      (fun w ↦ fullSubLift (enrichedLocalizationCell i ψ w) (hcell w)) fun w ↦
        fullSubLift_congr (enrichedLocalizationCell_condition i ψ w) _ _
  have hs : s₀ ≫ fullSubι P = 𝟙 _ := enrichedLocalization_hom_ext
    (by rw [toEnrichedLocalization_desc_assoc, fullSubLift_ι, Category.comp_id])
    (fun w ↦ by rw [enrichedLocalizationCell_desc_assoc, fullSubLift_ι, Category.comp_id])
  refine ⟨fun x ↦ ?_⟩
  let x' : enrichedLocalization i ψ :=
    ForgetEnrichment.to _ (C := TransportEnrichment (homotopyBase V)
      (enrichedLocalization i ψ)) x
  have hx : P x' := by
    have h := (s₀.obj x').2
    have h' : (fullSubι P).obj (s₀.obj x') = x' :=
      congrArg (fun F : enrichedLocalization i ψ ⟶ enrichedLocalization i ψ ↦ F.obj x') hs
    rw [← h']
    exact h
  obtain ⟨c, ⟨k⟩⟩ := hx
  exact ⟨_, ⟨k⟩⟩

variable [BraidedCategory V] (D : EnrichedCat.{w,u,w} V)

omit [ModelCategory (EnrichedCat V)] [WeakEquivalence e] [HasPushouts (EnrichedCat V)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)] in
/-- Every object of `h(C[W⁻¹] ⊗ D)` comes from `h(C ⊗ D)` up to isomorphism, if every object of
`h(C[W⁻¹])` comes from `hC`. -/
theorem essSurj_forgetHo_tensorMap {C' : EnrichedCat.{w,u,w} V} (j : C ⟶ C')
    (hess : (forgetHo j).EssSurj) : (forgetHo (tensorMap j (𝟙 D))).EssSurj := by
  refine ⟨fun y ↦ ?_⟩
  let p : tensorObj C' D :=
    ForgetEnrichment.to _ (C := TransportEnrichment (homotopyBase V) (tensorObj C' D)) y
  let c' : enrichedHo C' :=
    ForgetEnrichment.of _ (C := TransportEnrichment (homotopyBase V) C') p.1
  let c := (forgetHo j).objPreimage c'
  let k := (forgetHo j).objObjPreimageIso c'
  exact ⟨ForgetEnrichment.of _ (C := TransportEnrichment (homotopyBase V) (tensorObj C D))
    ⟨ForgetEnrichment.to _ (C := TransportEnrichment (homotopyBase V) C) c, p.2⟩,
    ⟨(forgetHo (tensorInl (C := C') p.2)).mapIso k⟩⟩

end EssSurj

/-! ### Isomorphisms in the homotopy category of `U°` -/

section Classes

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [ModelCategory S]
  [(weakEquivalences S).IsMonoidal]
  {B : Type b} [Category.{w} B] [EnrichedOrdinaryCategory S B] [ModelCategory B]
  {U : ObjectProperty B} [Small.{w} U.FullSubcategory]

local notation "Q[" C "]" => MorphismProperty.Q (weakEquivalences C)

omit [ModelCategory S] [(weakEquivalences S).IsMonoidal] in
theorem smallMap_bifibrantInclusion_comp {U U' U'' : ObjectProperty B}
    [Small.{w} U.FullSubcategory] [Small.{w} U'.FullSubcategory] [Small.{w} U''.FullSubcategory]
    (h : U ≤ U') (h' : U' ≤ U'') :
    smallMap (bifibrantInclusion S h) ≫ smallMap (bifibrantInclusion S h') =
      smallMap (bifibrantInclusion S (h.trans h')) := by
  rw [smallMap_comp, bifibrantInclusion_comp]

/-- The object of `hU°` given by an object of the small model of `U°`. -/
abbrev hoObj (X : smallModel S (bifibrantPart U).FullSubcategory) :
    enrichedHo (smallModel S (bifibrantPart U).FullSubcategory) :=
  ForgetEnrichment.of _
    (C := TransportEnrichment (homotopyBase S) (smallModel S (bifibrantPart U).FullSubcategory)) X

/-- The class in `hU°` of a map between bifibrant objects of `U`. -/
def hoClass {X Y : smallModel S (bifibrantPart U).FullSubcategory}
    (f : (originalObject S _ X).obj ⟶ (originalObject S _ Y).obj) :
    hoObj X ⟶ hoObj Y :=
  ForgetEnrichment.homOf (localizedBase S)
    (C := TransportEnrichment (homotopyBase S) (smallModel S (bifibrantPart U).FullSubcategory))
    (Functor.LaxMonoidal.ε (homotopyBase S) ≫ (homotopyBase S).map (eHomEquiv S f))

theorem hoClass_id (X : smallModel S (bifibrantPart U).FullSubcategory) :
    hoClass (𝟙 (originalObject S _ X).obj) = 𝟙 (hoObj X) := by
  rw [hoClass, eHomEquiv_id]
  exact ForgetEnrichment.homOf_eId (localizedBase S)
    (C := TransportEnrichment (homotopyBase S) (smallModel S (bifibrantPart U).FullSubcategory)) X

theorem hoClass_comp {X Y Z : smallModel S (bifibrantPart U).FullSubcategory}
    (f : (originalObject S _ X).obj ⟶ (originalObject S _ Y).obj)
    (g : (originalObject S _ Y).obj ⟶ (originalObject S _ Z).obj) :
    hoClass (f ≫ g) = hoClass f ≫ hoClass g := by
  let F := homotopyBase S
  let ε := Functor.LaxMonoidal.ε F
  change ε ≫ F.map (eHomEquiv S (f ≫ g)) =
    ((λ_ (𝟙_ (localizedBase S))).inv ≫
      ((ε ≫ F.map (eHomEquiv S f)) ⊗ₘ (ε ≫ F.map (eHomEquiv S g)))) ≫
      (Functor.LaxMonoidal.μ F _ _ ≫ F.map (eComp S (originalObject S _ X).obj
        (originalObject S _ Y).obj (originalObject S _ Z).obj))
  rw [eHomEquiv_comp, F.map_comp, F.map_comp, ← Category.assoc]
  rw [← Functor.LaxMonoidal.left_unitality_inv, Category.assoc, Category.assoc, Category.assoc,
    Category.assoc, ← Functor.LaxMonoidal.μ_natural_assoc,
    leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc, tensorHom_comp_tensorHom_assoc]

variable [IsMonoidalModelCategory S] (hBe : IsEnrichedModelCategory S B)

include hBe in
theorem hoClass_surjective {X Y : smallModel S (bifibrantPart U).FullSubcategory}
    (k : hoObj X ⟶ hoObj Y) :
    ∃ f : (originalObject S _ X).obj ⟶ (originalObject S _ Y).obj, hoClass f = k := by
  let M := hBe.modelTensors hBe.tensored.some
  have : IsCofibrant (𝟙_ S) := IsMonoidalModelCategory.isCofibrant_unit
  let X' := originalObject S _ X
  let Y' := originalObject S _ Y
  have : IsCofibrant X'.obj := X'.property.2.1
  have : IsFibrant Y'.obj := Y'.property.2.2
  let ε := Functor.Monoidal.εIso (homotopyBase S)
  let k' : (Q[S]).obj (𝟙_ S) ⟶ (Q[S]).obj (X'.obj ⟶[S] Y'.obj) :=
    ε.inv ≫ ForgetEnrichment.homTo (localizedBase S) k
  obtain ⟨f, hf⟩ := map_surjective_of_isLocalization (Q[B]) X'.obj Y'.obj
    ((M.unitLocalizedHomEquiv X'.obj Y'.obj).symm k')
  refine ⟨f, ?_⟩
  have h₁ : (Q[S]).map (eHomEquiv S f) = k' := by
    rw [← M.unitLocalizedHomEquiv_map, hf, Equiv.apply_symm_apply]
  change ForgetEnrichment.homOf (localizedBase S) (ε.hom ≫ (Q[S]).map (eHomEquiv S f)) = k
  rw [h₁]
  change ForgetEnrichment.homOf (localizedBase S)
    (ε.hom ≫ ε.inv ≫ ForgetEnrichment.homTo (localizedBase S) k) = k
  rw [Iso.hom_inv_id_assoc]
  exact ForgetEnrichment.homOf_homTo (localizedBase S) k

include hBe in
theorem hoClass_eq_iff {X Y : smallModel S (bifibrantPart U).FullSubcategory}
    (f g : (originalObject S _ X).obj ⟶ (originalObject S _ Y).obj) :
    hoClass f = hoClass g ↔ (Q[B]).map f = (Q[B]).map g := by
  let M := hBe.modelTensors hBe.tensored.some
  have : IsCofibrant (𝟙_ S) := IsMonoidalModelCategory.isCofibrant_unit
  have : IsCofibrant (originalObject S _ X).obj := (originalObject S _ X).property.2.1
  have : IsFibrant (originalObject S _ Y).obj := (originalObject S _ Y).property.2.2
  rw [localization_map_eq_iff_eHomEquiv (Q[S]) (Q[B]) M f g]
  constructor
  · intro h
    have h' := congrArg (ForgetEnrichment.homTo (localizedBase S)) h
    simp only [hoClass, ForgetEnrichment.homTo_homOf] at h'
    exact (Iso.cancel_iso_hom_left (Functor.Monoidal.εIso (homotopyBase S)) _ _).1 h'
  · intro h
    exact congrArg (fun k ↦ ForgetEnrichment.homOf (localizedBase S)
      (C := TransportEnrichment (homotopyBase S) (smallModel S (bifibrantPart U).FullSubcategory))
      (Functor.LaxMonoidal.ε (homotopyBase S) ≫ k)) h

include hBe in
/-- A map between bifibrant objects of `U` is a weak equivalence if and only if its class in
the homotopy category of `U°` is an isomorphism. -/
theorem isIso_hoClass_iff {X Y : smallModel S (bifibrantPart U).FullSubcategory}
    (f : (originalObject S _ X).obj ⟶ (originalObject S _ Y).obj) :
    IsIso (hoClass f) ↔ WeakEquivalence f := by
  rw [weakEquivalence_iff_localization_isIso]
  constructor
  · intro h
    obtain ⟨g, hg⟩ := hoClass_surjective hBe (inv (hoClass f))
    refine ⟨(Q[B]).map g, ?_, ?_⟩
    · rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id]
      refine (hoClass_eq_iff hBe _ _).1 ?_
      rw [hoClass_comp, hoClass_id, hg, IsIso.hom_inv_id]
    · rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id]
      refine (hoClass_eq_iff hBe _ _).1 ?_
      rw [hoClass_comp, hoClass_id, hg, IsIso.inv_hom_id]
  · intro h
    let X' := originalObject S _ X
    let Y' := originalObject S _ Y
    have : IsCofibrant X'.obj := X'.property.2.1
    have : IsFibrant X'.obj := X'.property.2.2
    have : IsCofibrant Y'.obj := Y'.property.2.1
    have : IsFibrant Y'.obj := Y'.property.2.2
    obtain ⟨g, hg⟩ := map_surjective_of_isLocalization (Q[B]) Y'.obj X'.obj (inv ((Q[B]).map f))
    refine ⟨hoClass g, ?_, ?_⟩
    · rw [← hoClass_comp, ← hoClass_id, hoClass_eq_iff hBe, CategoryTheory.Functor.map_comp,
        hg, IsIso.hom_inv_id, CategoryTheory.Functor.map_id]
    · rw [← hoClass_comp, ← hoClass_id, hoClass_eq_iff hBe, CategoryTheory.Functor.map_comp,
        hg, IsIso.inv_hom_id, CategoryTheory.Functor.map_id]

variable [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)] in
include hBe in
/-- An edge `[1] → U°` classifies an isomorphism of `hU°` if and only if the underlying map of
`B` is a weak equivalence. -/
theorem isIso_localizedClassifiedEdge_iff
    (k : walkingArrow (𝟙_ S) ⟶ smallModel S (bifibrantPart U).FullSubcategory) :
    IsIso (localizedClassifiedEdge k) ↔
      WeakEquivalence ((eHomEquiv S).symm (k.map WalkingArrow.Obj.source
        WalkingArrow.Obj.target) : (originalObject S _ (k.obj WalkingArrow.Obj.source)).obj ⟶
          (originalObject S _ (k.obj WalkingArrow.Obj.target)).obj) := by
  rw [← isIso_hoClass_iff hBe]
  have : localizedClassifiedEdge k = hoClass ((eHomEquiv S).symm (k.map
      WalkingArrow.Obj.source WalkingArrow.Obj.target) :
        (originalObject S _ (k.obj WalkingArrow.Obj.source)).obj ⟶
          (originalObject S _ (k.obj WalkingArrow.Obj.target)).obj) := by
    rw [hoClass, Equiv.apply_symm_apply]
    rfl
  rw [this]

end Classes

/-! ### The walking arrow is cofibrant -/

section WalkingArrow

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal]

/-- The walking arrow `[1]_S` is cofibrant in the model structure of HTT Proposition A.3.2.4 on
`S`-enriched categories, for every excellent `S`. -/
theorem isCofibrant_walkingArrow (hS : IsExcellentModelCategory S) :
    letI := hS.enrichedModel
    IsCofibrant (walkingArrow.{w} (𝟙_ S)) := by
  let := hS.enrichedModel
  have := hS.isLocallyPresentable
  have := hS.preservesColimits_tensorLeft
  have := hS.preservesColimits_tensorRight
  have := hS.allCofibrant (𝟙_ S)
  obtain ⟨I, A, B, i, -, -, hI, -⟩ := hS.exists_generators
  exact isCofibrant_walkingArrow_unit i hI
    (hS.enrichedModel_cofibrations.trans (weakSaturation_eq_enrichedCofibrations i hI).symm)

end WalkingArrow

open EnrichedChunk EvaluationMap
open scoped EnrichedChunk

/-! ### `Hom_{hCat_S}(-, 𝒜°)` and Proposition A.3.5.5 -/

section Chunks

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S] [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S]
  [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] [MonoidalClosed S]

variable {B : Type b} [Category.{w} B] [EnrichedOrdinaryCategory S B] [ModelCategory B]

variable (hS : IsExcellentModelCategory S) (hB : IsCombinatorialModelCategory.{w} B)
  (hBe : IsEnrichedModelCategory S B)

omit [HasLimitsOfSize.{w, w} S] [MonoidalClosed S] in
include hB hBe in
/-- The identification of representatives of `Hom_{hCat_S}(X, 𝒜°)` is an equivalence relation:
any two chunks lie in a common chunk (Lemma A.3.4.15). -/
theorem chunkHom_rel_equivalence (X : EnrichedCat.{w,u,w} S) :
    Equivalence (ChunkHom.Rel (S := S) (hS := hS) (C := X) (A := B)) := by
  refine ⟨fun x ↦ ⟨x.U, inferInstance, le_rfl, le_rfl, x.isChunk, rfl⟩,
    fun ⟨W, hW, hx, hy, hc, h⟩ ↦ ⟨W, hW, hy, hx, hc, h.symm⟩, ?_⟩
  rintro x y z ⟨W₁, hW₁, hx₁, hy₁, -, h₁⟩ ⟨W₂, hW₂, hy₂, hz₂, -, h₂⟩
  obtain ⟨V, hVs, hVX, hV⟩ := exists_chunk hS hB hBe
    (Shrink.{w} W₁.FullSubcategory ⊕ Shrink.{w} W₂.FullSubcategory)
    (Sum.elim (fun i ↦ ((equivShrink _).symm i).obj) (fun i ↦ ((equivShrink _).symm i).obj))
  have h₁V : W₁ ≤ V := fun Y hY ↦ by simpa using hVX (Sum.inl (equivShrink _ ⟨Y, hY⟩))
  have h₂V : W₂ ≤ V := fun Y hY ↦ by simpa using hVX (Sum.inr (equivShrink _ ⟨Y, hY⟩))
  refine ⟨V, hVs, hx₁.trans h₁V, hz₂.trans h₂V, hV, ?_⟩
  let := hS.enrichedModel
  rw [← smallMap_bifibrantInclusion_comp hx₁ h₁V, ← smallMap_bifibrantInclusion_comp hz₂ h₂V,
    Functor.map_comp, Functor.map_comp, reassoc_of% h₁, ← reassoc_of% h₂, ← Functor.map_comp,
    ← Functor.map_comp, smallMap_bifibrantInclusion_comp, smallMap_bifibrantInclusion_comp]

omit [HasLimitsOfSize.{w, w} S] [MonoidalClosed S] in
include hB hBe in
theorem chunkHom_rel_of_eq {X : EnrichedCat.{w,u,w} S} {x y : ChunkHom S hS X B}
    (h : (Quot.mk _ x : BifibrantHom S hS X B) = Quot.mk _ y) : x.Rel y :=
  (chunkHom_rel_equivalence hS hB hBe X).eqvGen_iff.1 (Quot.eqvGen_exact h)

/-- A representative `x` of a map `X → 𝒜°` inverts a family of morphisms of `X`. -/
def ChunkHom.Inverts {X : EnrichedCat.{w,u,w} S} (x : ChunkHom S hS X B)
    {ι : Type*} (ψ : ι → (walkingArrow (𝟙_ S) ⟶ X)) : Prop :=
  letI := hS.enrichedModel
  ∀ k, IsIso ((inducedHoFunctor hS.enrichedModel_weakEquivalences x.hom).map
    (localizedClassifiedEdge (ψ k)))

omit [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S] [HasLimitsOfSize.{0, 0} S]
  [MonoidalClosed S] in
theorem ChunkHom.inverts_comp_iff {X : EnrichedCat.{w,u,w} S} {U W : ObjectProperty B}
    [Small.{w} U.FullSubcategory] [Small.{w} W.FullSubcategory] (hUW : U ≤ W)
    (f : (hoFunctor hS).obj X ⟶ (hoFunctor hS).obj
      (smallModel S (bifibrantPart U).FullSubcategory))
    {x y : enrichedHo X} (m : x ⟶ y) :
    letI := hS.enrichedModel
    IsIso ((inducedHoFunctor hS.enrichedModel_weakEquivalences
      (f ≫ (hoFunctor hS).map (smallMap (bifibrantInclusion S hUW)))).map m) ↔
      IsIso ((inducedHoFunctor hS.enrichedModel_weakEquivalences f).map m) :=
  letI := hS.enrichedModel
  isIso_inducedHoFunctor_comp_map_iff_of_map hS.enrichedModel_weakEquivalences f _
    (smallMap_bifibrantInclusion_map_weakEquivalence hUW) m

omit [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S] [MonoidalClosed S] in
theorem ChunkHom.Rel.inverts_iff {X : EnrichedCat.{w,u,w} S} {x y : ChunkHom S hS X B}
    (h : x.Rel y) {ι : Type*} (ψ : ι → (walkingArrow (𝟙_ S) ⟶ X)) :
    x.Inverts hS ψ ↔ y.Inverts hS ψ := by
  obtain ⟨W, hW, hx, hy, -, he⟩ := h
  refine forall_congr' fun k ↦ ?_
  rw [← ChunkHom.inverts_comp_iff hS hx, he, ChunkHom.inverts_comp_iff hS hy]

end Chunks

/-! ### Proposition A.3.5.5 for maps to `𝒜°` -/

section LocalizationChunks

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S] [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S]
  [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] [MonoidalClosed S]

variable (hS : IsExcellentModelCategory S)
  {B : Type b} [Category.{w} B] [EnrichedOrdinaryCategory S B] [ModelCategory B]
  (hB : IsCombinatorialModelCategory.{w} B) (hBe : IsEnrichedModelCategory S B)
  {E : EnrichedCat.{w,u,w} S} (i : walkingArrow (𝟙_ S) ⟶ E)
  (e : E ⟶ walkingIsomorphism S) (he : i ≫ e = walkingArrowToIsomorphism S)
  (hi : letI := hS.enrichedModel; Cofibration i) (hwe : letI := hS.enrichedModel; WeakEquivalence e)
  {C : EnrichedCat.{w,u,w} S} {W : Type w} (ψ : W → (walkingArrow (𝟙_ S) ⟶ C))

omit [HasLimitsOfSize.{w, w} S] [MonoidalClosed S] in
include hB hBe he hi hwe in
/-- HTT Proposition A.3.5.5 for `Hom_{hCat_S}(-, 𝒜°)`, injectivity. -/
theorem bifibrantHom_precomp_localization_injective :
    letI := hS.enrichedModel
    Function.Injective (BifibrantHom.precomp (B := B) hS
      ((hoFunctor hS).map (toEnrichedLocalization i ψ))) := by
  let := hS.enrichedModel
  have := hS.allCofibrant (𝟙_ S)
  have : IsCofibrant (walkingArrow.{w} (𝟙_ S)) := isCofibrant_walkingArrow hS
  intro a c
  induction a using Quot.ind with | mk x => ?_
  induction c using Quot.ind with | mk y => ?_
  intro h
  obtain ⟨W', hW', hx, hy, hc, h'⟩ := chunkHom_rel_of_eq hS hB hBe h
  refine Quot.sound ⟨W', hW', hx, hy, hc, ?_⟩
  refine enrichedLocalization_precomp_injective hS.enrichedModel_weakEquivalences
    hS.enrichedModel_isLeftProper hS.enrichedModel_enrichedInvertibility i e he ψ _ ?_
  change (toHoEnrichedCat S).map (toEnrichedLocalization i ψ) ≫ x.hom ≫ _ =
    (toHoEnrichedCat S).map (toEnrichedLocalization i ψ) ≫ y.hom ≫ _
  rw [← Category.assoc, ← Category.assoc]
  exact h'

omit [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S] [MonoidalClosed S] in
include he hi hwe in
/-- HTT Proposition A.3.5.5 for `Hom_{hCat_S}(-, 𝒜°)`: a representative inverting the family
comes from `C[W⁻¹]`. -/
theorem bifibrantHom_precomp_localization_exists (x : ChunkHom S hS C B)
    (hx : x.Inverts hS ψ) :
    letI := hS.enrichedModel
    ∃ z, BifibrantHom.precomp hS ((hoFunctor hS).map (toEnrichedLocalization i ψ)) z =
      Quot.mk _ x := by
  let := hS.enrichedModel
  have : IsCofibrant (walkingArrow.{w} (𝟙_ S)) := isCofibrant_walkingArrow hS
  have hmem : x.hom ∈ Set.range (fun φ : (toHoEnrichedCat S).obj (enrichedLocalization i ψ) ⟶
      (toHoEnrichedCat S).obj (smallModel S (bifibrantPart x.U).FullSubcategory) ↦
        (toHoEnrichedCat S).map (toEnrichedLocalization i ψ) ≫ φ) := by
    rw [enrichedLocalization_precomp_range hS.enrichedModel_weakEquivalences
      hS.enrichedModel_isLeftProper hS.enrichedModel_enrichedInvertibility i e he ψ]
    exact hx
  obtain ⟨φ, hφ⟩ := hmem
  refine ⟨Quot.mk _ ⟨x.U, x.isChunk, φ⟩, ?_⟩
  obtain ⟨U, hU, hom⟩ := x
  exact congrArg (Quot.mk _) (congrArg (ChunkHom.mk U hU) hφ)

end LocalizationChunks

/-! ### Embedding a small `S`-enriched category in a chunk -/

section Embedding

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S] [IsMonoidalModelCategory S] [HasLimitsOfSize.{0, 0} S]

/-- Every small `S`-enriched category admits an enriched functor to the fibrant-cofibrant part of
a chunk (with a small set of objects) of a combinatorial `S`-enriched model category, inducing
weak equivalences of mapping objects (Lemma A.3.4.6 and Lemma A.3.4.15). -/
theorem exists_chunkEmbedding (hS : IsExcellentModelCategory S) (A : EnrichedCat.{w,u,w} S) :
    ∃ (B : Type (max u w)) (_ : Category.{w} B) (_ : EnrichedOrdinaryCategory S B)
      (_ : ModelCategory B), IsCombinatorialModelCategory.{w} B ∧
      IsEnrichedModelCategory S B ∧ ∃ (V : ObjectProperty B)
        (_ : Small.{w} V.FullSubcategory), IsChunk S V ∧
        ∃ G : A ⟶ smallModel S (bifibrantPart V).FullSubcategory,
          ∀ x y, WeakEquivalence (G.map x y) := by
  obtain ⟨B, _, _, _, hB, hBe, U, -, F, hF⟩ := exists_enrichedWeakEquivalence_bifibrantChunk hS A
  obtain ⟨V, hVs, hVX, hV⟩ := exists_chunk hS hB hBe A (fun a ↦ (F.obj a).obj)
  let F' : EnrichedFunctor S A (bifibrantPart V).FullSubcategory :=
    { obj a := ⟨(F.obj a).obj, hVX a, (F.obj a).property.2⟩
      map := F.map
      map_id := F.map_id
      map_comp := F.map_comp }
  refine ⟨B, _, _, _, hB, hBe, V, hVs, hV, shrinkTarget F', fun x y ↦ ?_⟩
  change WeakEquivalence (F.map x y ≫ eqToHom _)
  have := (weakEquivalence_iff (F.map x y)).2 (hF.1 x y)
  infer_instance

end Embedding

/-! ### Evaluating at an object of `D` -/

section EvaluationBase

variable {S : Type u} [Category.{w} S] [MonoidalCategory S]
  {B : Type b} [Category.{w} B] [EnrichedOrdinaryCategory S B] [ModelCategory B]

theorem weakEquivalence_eHomEquiv_symm_comp_eqToHom {P Q P' Q' : B} (hP : P = P')
    (hQ : Q = Q') (v : 𝟙_ S ⟶ (P ⟶[S] Q)) (h : (P ⟶[S] Q) = (P' ⟶[S] Q')) :
    WeakEquivalence ((eHomEquiv S).symm (v ≫ eqToHom h) : P' ⟶ Q') ↔
      WeakEquivalence ((eHomEquiv S).symm v) := by
  subst hP hQ
  simp

/-- Shrinking the target does not change whether the underlying map of a point is a weak
equivalence. -/
theorem weakEquivalence_shrinkTarget_iff {X : EnrichedCat.{w,u,w} S} {W₀ : ObjectProperty B}
    [Small.{w} W₀.FullSubcategory]
    (F : EnrichedFunctor S X (bifibrantPart W₀).FullSubcategory)
    {x y : X} (v : 𝟙_ S ⟶ (x ⟶[S] y)) :
    WeakEquivalence ((eHomEquiv S).symm (v ≫ (shrinkTarget F).map x y) :
      (originalObject S _ ((shrinkTarget F).obj x)).obj ⟶
        (originalObject S _ ((shrinkTarget F).obj y)).obj) ↔
      WeakEquivalence ((eHomEquiv S).symm (v ≫ F.map x y) : (F.obj x).obj ⟶ (F.obj y).obj) := by
  change WeakEquivalence ((eHomEquiv S).symm (v ≫ (F.map x y ≫ eqToHom _))) ↔ _
  rw [← Category.assoc]
  exact weakEquivalence_eHomEquiv_symm_comp_eqToHom
    (congrArg (fun Z : (bifibrantPart W₀).FullSubcategory ↦ Z.obj)
      ((equivShrink _).symm_apply_apply _).symm)
    (congrArg (fun Z : (bifibrantPart W₀).FullSubcategory ↦ Z.obj)
      ((equivShrink _).symm_apply_apply _).symm) _ _

end EvaluationBase

section Evaluation

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S] [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S]
  [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] [MonoidalClosed S]
  {B : Type b} [Category.{w} B] [EnrichedOrdinaryCategory S B] [ModelCategory B]
  {D : EnrichedCat.{w,u,w} S} [ModelCategory (EnrichedFunctorCategory S D B)]
  (U' : ObjectProperty (EnrichedFunctorCategory S D B)) [Small.{w} U'.FullSubcategory]
  (Wc : ObjectProperty B) [Small.{w} Wc.FullSubcategory]
  (hUW : ∀ (F : (bifibrantPart U').FullSubcategory) (x : D),
    bifibrantPart Wc (F.obj.toEnrichedFunctor.obj x))

omit [IsMonoidalModelCategory S] [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] [Small.{w} Wc.FullSubcategory] in
/-- On mapping objects, the slice at `d` followed by the evaluation is the projection of the
mapping object of diagrams to the component at `d`. -/
theorem productSlice_evaluate_map (X Y : smallModel S (bifibrantPart U').FullSubcategory)
    (d : D) :
    (productSlice _ d).map X Y ≫
      ((EnrichedTensor.map S (EnrichedFunctor.id S D) (toOriginal S _)).comp S
        (evaluate U' Wc hUW)).map ((productSlice _ d).obj X) ((productSlice _ d).obj Y) =
      diagramEnrichedHomProjection (originalObject S _ X).obj.toEnrichedFunctor
        (originalObject S _ Y).obj.toEnrichedFunctor d := by
  change ((λ_ _).inv ≫ (eId S d ⊗ₘ 𝟙 _)) ≫ ((𝟙 _ ⊗ₘ 𝟙 _) ≫
      DiagramCurrying.compose ((originalObject S _ X).obj.toEnrichedFunctor.map d d)
        (𝟙 _ ≫ diagramEnrichedHomProjection (originalObject S _ X).obj.toEnrichedFunctor
          (originalObject S _ Y).obj.toEnrichedFunctor d)) = _
  rw [id_tensorHom_id, Category.id_comp, Category.assoc, DiagramCurrying.tensorHom_compose,
    EnrichedFunctor.map_id, DiagramCurrying.compose_eId_left, Iso.inv_hom_id_assoc,
    Category.id_comp, Category.id_comp]

omit [IsMonoidalModelCategory S] [HasLimitsOfSize.{0, 0} S] [(weakEquivalences S).IsMonoidal] in
/-- The edge `[1] → U° → D ⊗ U° → W°` at `d` has underlying map the component at `d`. -/
theorem weakEquivalence_evaluation_iff
    (k : walkingArrow (𝟙_ S) ⟶ smallModel S (bifibrantPart U').FullSubcategory) (d : D) :
    WeakEquivalence ((eHomEquiv S).symm
      ((k ≫ productSlice _ d ≫ evaluationHom U' Wc hUW).map WalkingArrow.Obj.source
        WalkingArrow.Obj.target) :
        (originalObject S _ ((k ≫ productSlice _ d ≫ evaluationHom U' Wc hUW).obj
          WalkingArrow.Obj.source)).obj ⟶
        (originalObject S _ ((k ≫ productSlice _ d ≫ evaluationHom U' Wc hUW).obj
          WalkingArrow.Obj.target)).obj) ↔
      WeakEquivalence (component ((eHomEquiv S).symm (k.map WalkingArrow.Obj.source
        WalkingArrow.Obj.target) : (originalObject S _ (k.obj WalkingArrow.Obj.source)).obj ⟶
          (originalObject S _ (k.obj WalkingArrow.Obj.target)).obj) d) := by
  let v := k.map WalkingArrow.Obj.source WalkingArrow.Obj.target
  have hv : v ≫ diagramEnrichedHomProjection _ _ d = eHomEquiv S (component
      ((eHomEquiv S).symm v : (originalObject S _ (k.obj
        WalkingArrow.Obj.source)).obj ⟶ (originalObject S _ (k.obj
          WalkingArrow.Obj.target)).obj) d) := by
    rw [← diagram_eHomEquiv_π, Equiv.apply_symm_apply]
  have e₁ : (k ≫ productSlice _ d ≫ evaluationHom U' Wc hUW).map WalkingArrow.Obj.source
      WalkingArrow.Obj.target =
        (v ≫ (productSlice _ d).map _ _) ≫ (evaluationHom U' Wc hUW).map _ _ :=
    (Category.assoc _ _ _).symm
  rw [e₁]
  refine (weakEquivalence_shrinkTarget_iff
    ((EnrichedTensor.map S (EnrichedFunctor.id S D) (toOriginal S _)).comp S
      (evaluate U' Wc hUW))
    (v ≫ (productSlice _ d).map _ _ : 𝟙_ S ⟶ _)).trans ?_
  rw [Category.assoc, productSlice_evaluate_map, hv]
  change WeakEquivalence ((eHomEquiv S).symm (eHomEquiv S (component
    ((eHomEquiv S).symm v : (originalObject S _ (k.obj
        WalkingArrow.Obj.source)).obj ⟶ (originalObject S _ (k.obj
          WalkingArrow.Obj.target)).obj) d)) :
    (originalObject S _ (k.obj WalkingArrow.Obj.source)).obj.toEnrichedFunctor.obj d ⟶
      (originalObject S _ (k.obj WalkingArrow.Obj.target)).obj.toEnrichedFunctor.obj d) ↔ _
  rw [Equiv.symm_apply_apply]

end Evaluation

/-! ### Evaluation reflects the inverted edges -/

section Reflect

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S] [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S]
  [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] [MonoidalClosed S]
  (hS : IsExcellentModelCategory S)

omit [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S] [HasLimitsOfSize.{0, 0} S]
  [MonoidalClosed S] in
/-- The slices `X → D ⊗ X` are natural on `hCat_S`. -/
theorem productSlice_tensorLeftHom {D X Y : EnrichedCat.{w,u,w} S}
    (a : (hoFunctor hS).obj X ⟶ (hoFunctor hS).obj Y) (d : D) :
    (hoFunctor hS).map (productSlice X d) ≫ tensorLeftHom a =
      a ≫ (hoFunctor hS).map (productSlice Y d) := by
  let := hS.enrichedModel
  let σ : 𝟭 (EnrichedCat.{w,u,w} S) ⟶ tensorLeftCat D :=
    { app := fun X ↦ productSlice X d
      naturality := fun _ _ f ↦ (productSlice_naturality f d).symm }
  let : Localization.Lifting (toHoEnrichedCat S) (weakEquivalences (EnrichedCat.{w,u,w} S))
      (tensorLeftCat D ⋙ toHoEnrichedCat S) (hoTensorLeft hS D) := ⟨hoTensorLeftIso hS D⟩
  let τ := Localization.liftNatTrans (toHoEnrichedCat S)
    (weakEquivalences (EnrichedCat.{w,u,w} S)) (toHoEnrichedCat S)
    (tensorLeftCat D ⋙ toHoEnrichedCat S) (𝟭 _) (hoTensorLeft hS D)
    (Functor.whiskerRight σ (toHoEnrichedCat S))
  have hτ (Z : EnrichedCat.{w,u,w} S) :
      τ.app ((toHoEnrichedCat S).obj Z) =
        (toHoEnrichedCat S).map (productSlice Z d) ≫ (hoTensorLeftIso hS D).inv.app Z := by
    rw [Localization.liftNatTrans_app]
    simp [σ, Localization.Lifting.iso]
    rfl
  have h := τ.naturality a
  rw [hτ, hτ] at h
  change (toHoEnrichedCat S).map (productSlice X d) ≫ (hoTensorLeftIso hS D).inv.app X ≫
    (hoTensorLeft hS D).map a ≫ (hoTensorLeftIso hS D).hom.app Y = _
  have h' := congrArg (· ≫ (hoTensorLeftIso hS D).hom.app Y) h
  simp only [Functor.id_map, Category.assoc, Iso.inv_hom_id_app] at h'
  exact h'.symm

variable {B : Type b} [Category.{w} B] [EnrichedOrdinaryCategory S B] [ModelCategory B]
  (hB : IsCombinatorialModelCategory.{w} B) (hBe : IsEnrichedModelCategory S B)
  (D : EnrichedCat.{w,u,w} S) [ModelCategory (EnrichedFunctorCategory S D B)]
  (hP : IsProjectiveModel S D B)

omit [HasLimitsOfSize.{0, 0} S] in
include hS hB hBe hP in
/-- A morphism of `hU°` for a chunk `U` of diagrams is invertible as soon as each of its
evaluations is invertible. -/
theorem isIso_of_forall_evaluation (U' : ObjectProperty (EnrichedFunctorCategory S D B))
    [Small.{w} U'.FullSubcategory] (Wc : ObjectProperty B) [Small.{w} Wc.FullSubcategory]
    (hUW : ∀ (F : (bifibrantPart U').FullSubcategory) (x : D),
      bifibrantPart Wc (F.obj.toEnrichedFunctor.obj x))
    {x y : enrichedHo (smallModel S (bifibrantPart U').FullSubcategory)} (m : x ⟶ y)
    (hm : ∀ d, IsIso ((forgetHo (productSlice _ d ≫ evaluationHom U' Wc hUW)).map m)) :
    IsIso m := by
  have hBe' := (diagram_isCombinatorial hS D hB hBe hP).2
  obtain ⟨f, rfl⟩ := hoClass_surjective hBe' (X := x) (Y := y) m
  rw [isIso_hoClass_iff hBe', weakEquivalence_iff, hP.weakEquivalences_eq]
  intro d
  rw [← weakEquivalence_iff]
  let k : walkingArrow (𝟙_ S) ⟶ smallModel S (bifibrantPart U').FullSubcategory :=
    WalkingArrow.desc (𝟙_ S) x y (eHomEquiv S f)
  have hk : hoClass f = localizedClassifiedEdge k := rfl
  have h := hm d
  rw [hk, ← localizedClassifiedEdge_comp, isIso_localizedClassifiedEdge_iff hBe,
    weakEquivalence_evaluation_iff] at h
  change WeakEquivalence (component ((eHomEquiv S).symm (eHomEquiv S f)) d) at h
  rwa [Equiv.symm_apply_apply] at h

include hB hBe hP in
/-- The step `Hom^W(C, (𝒜^D)°) ≃ Hom^{W'}(C ⊗ D, 𝒜°)` of the printed proof, in the direction used:
if the composite of `y : C → (𝒜^D)°` with the evaluation, a map `D ⊗ C → 𝒜°` of `hCat_S`, inverts
the morphisms `(id_d, w)`, then `y` inverts `W`. -/
theorem evaluationReflectsInverting_aux (C : EnrichedCat.{w,u,w} S) {W : Type w}
    (ψ : W → (walkingArrow (𝟙_ S) ⟶ C))
    (y : ChunkHom S hS C (EnrichedFunctorCategory S D B))
    (h : (compEvaluationRep hS hB hBe D hP y).Inverts hS
      (fun q : W × D ↦ ψ q.1 ≫ productSlice C q.2)) :
    y.Inverts hS ψ := by
  let := hS.enrichedModel
  intro w
  refine isIso_of_forall_evaluation hS hB hBe D hP y.U _
    (evaluationChunk_values hS hB hBe D hP y.U) _ fun d ↦ ?_
  have h' := h (w, d)
  change IsIso ((inducedHoFunctor hS.enrichedModel_weakEquivalences
    (tensorLeftHom y.hom ≫ (toHoEnrichedCat S).map _)).map
      (localizedClassifiedEdge (ψ w ≫ productSlice C d))) at h'
  rw [← isIso_inducedHoFunctor_map_comp_iff hS.enrichedModel_weakEquivalences, ← Category.assoc,
    productSlice_tensorLeftHom, Category.assoc, ← (toHoEnrichedCat S).map_comp,
    isIso_inducedHoFunctor_comp_forgetHo_iff] at h'
  exact h'

/-- The step of the printed proof of HTT Lemma A.3.5.14 identifying the maps `C → (𝒜^D)°`
inverting `W` with the maps `C ⊗ D → 𝒜°` inverting `W'` (by Proposition A.3.4.13), in the
direction used here: if the composite with the evaluation, a map `D ⊗ C → 𝒜°` of `hCat_S`,
inverts the morphisms `(id_d, w)`, then `C → (𝒜^D)°` inverts `W`. -/
def EvaluationReflectsInverting : Prop :=
  ∀ (B : Type (max u w)) [Category.{w} B] [EnrichedOrdinaryCategory S B] [ModelCategory B]
    (hB : IsCombinatorialModelCategory.{w} B) (hBe : IsEnrichedModelCategory S B)
    (D : EnrichedCat.{w,u,w} S) [ModelCategory (EnrichedFunctorCategory S D B)]
    (hP : IsProjectiveModel S D B) (C : EnrichedCat.{w,u,w} S) (W : Type w)
    (ψ : W → (walkingArrow (𝟙_ S) ⟶ C))
    (y : ChunkHom S hS C (EnrichedFunctorCategory S D B)),
    (compEvaluationRep hS hB hBe D hP y).Inverts hS
        (fun q : W × D ↦ ψ q.1 ≫ productSlice C q.2) →
      y.Inverts hS ψ

/-- `EvaluationReflectsInverting` holds for every excellent `S`. -/
theorem evaluationReflectsInverting : EvaluationReflectsInverting hS :=
  fun _ _ _ _ hB hBe D _ hP C _ ψ y h ↦ evaluationReflectsInverting_aux hS hB hBe D hP C ψ y h

end Reflect

/-! ### HTT Lemma A.3.5.14 -/

section Lemma

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S] [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S]
  [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] [MonoidalClosed S]
  (hS : IsExcellentModelCategory S)

section Precomp

variable {A : EnrichedCat.{w,u,w} S} {B : Type b} [Category.{w} B]
  [EnrichedOrdinaryCategory S B] [ModelCategory B]
  (hB : IsCombinatorialModelCategory.{w} B) (hBe : IsEnrichedModelCategory S B)
  {V : ObjectProperty B} [Small.{w} V.FullSubcategory] (hV : IsChunk S V)
  (G : A ⟶ smallModel S (bifibrantPart V).FullSubcategory)
  (hG : ∀ x y, WeakEquivalence (G.map x y))

include hB hBe hG in
/-- The last step of the range argument: a map `X' → 𝒜°` whose composite with `g : X → X'`
factors through `A`, itself factors through `A`, provided every object of `hX'` comes from
`hX`. -/
theorem exists_comp_eq_of_precomp {X X' : EnrichedCat.{w,u,w} S} (g : X ⟶ X')
    (hess : (forgetHo g).EssSurj)
    (χ : (hoFunctor hS).obj X ⟶ (hoFunctor hS).obj A)
    (z : ChunkHom S hS X' B)
    (hz : BifibrantHom.precomp hS ((hoFunctor hS).map g) (Quot.mk _ z) =
      Quot.mk _ ⟨V, hV, χ ≫ (hoFunctor hS).map G⟩) :
    ∃ φ, (hoFunctor hS).map g ≫ φ = χ := by
  let := hS.enrichedModel
  let L := toHoEnrichedCat S
  have hW := hS.enrichedModel_weakEquivalences
  obtain ⟨W', hW's, h₁, h₂, -, hrel⟩ := chunkHom_rel_of_eq hS hB hBe hz
  change (L.map g ≫ z.hom) ≫ _ = (χ ≫ L.map G) ≫ _ at hrel
  let G' := G ≫ smallMap (bifibrantInclusion S h₂)
  have hG' (x y) : WeakEquivalence (G'.map x y) := by
    have := smallMap_bifibrantInclusion_map_weakEquivalence h₂ (G.obj x) (G.obj y)
    change WeakEquivalence (G.map x y ≫ _)
    infer_instance
  let ζ := z.hom ≫ L.map (smallMap (bifibrantInclusion S h₁))
  have heq : χ ≫ L.map G' = L.map g ≫ ζ := by
    rw [Functor.map_comp, ← Category.assoc, ← hrel, Category.assoc]
  obtain ⟨-, hrng⟩ := fullyFaithful_classes hS G' hG' X'
  obtain ⟨hinj, -⟩ := fullyFaithful_classes hS G' hG' X
  obtain ⟨φ, hφ⟩ := (hrng ζ).2 (by
    rintro Y ⟨y, ⟨eY⟩⟩
    let x₀ := (forgetHo g).objPreimage y
    let ex := (forgetHo g).objObjPreimageIso y
    obtain ⟨a₁⟩ := inducedHoFunctor_comp hW χ (L.map G')
    obtain ⟨b₁⟩ := inducedHoFunctor_map hW G'
    obtain ⟨a₂⟩ := inducedHoFunctor_comp hW (L.map g) ζ
    obtain ⟨b₂⟩ := inducedHoFunctor_map hW g
    refine ⟨(inducedHoFunctor hW χ).obj x₀, ⟨?_⟩⟩
    exact (b₁.app _).symm ≪≫ (a₁.app x₀).symm ≪≫
      eqToIso (congrArg (fun f ↦ (inducedHoFunctor hW f).obj x₀) heq) ≪≫ a₂.app x₀ ≪≫
      (inducedHoFunctor hW ζ).mapIso (b₂.app x₀ ≪≫ ex) ≪≫ eY)
  refine ⟨φ, @hinj (L.map g ≫ φ) χ ?_⟩
  change (L.map g ≫ φ) ≫ L.map G' = χ ≫ L.map G'
  rw [Category.assoc, hφ, heq]

end Precomp

variable {E : EnrichedCat.{w,u,w} S} (i : walkingArrow (𝟙_ S) ⟶ E)
  (e : E ⟶ walkingIsomorphism S) (he : i ≫ e = walkingArrowToIsomorphism S)
  (hi : letI := hS.enrichedModel; Cofibration i)
  (hwe : letI := hS.enrichedModel; WeakEquivalence e)
  {C : EnrichedCat.{w,u,w} S} {W : Type w} (ψ : W → (walkingArrow (𝟙_ S) ⟶ C))
  (D : EnrichedCat.{w,u,w} S)

include he hi hwe in
/-- **HTT Lemma A.3.5.14**, the test of `weakEquivalence_tensorLocalizationMap_iff` for every
target `A`: composition with `C ⊗ D → C[W⁻¹] ⊗ D` is an injection
`Hom_{hCat_S}(C[W⁻¹] ⊗ D, A) → Hom_{hCat_S}(C ⊗ D, A)` onto the maps inverting `W'`. -/
theorem tensorLocalizationTest_excellent (A : EnrichedCat.{w,u,w} S) :
    letI := hS.enrichedModel
    TensorLocalizationTest hS.enrichedModel_weakEquivalences i ψ D A := by
  let := hS.enrichedModel
  let L := toHoEnrichedCat S
  have hW := hS.enrichedModel_weakEquivalences
  have hess := essSurj_forgetHo_toEnrichedLocalization hW i e he ψ
  obtain ⟨B, _, _, _, hB, hBe, V, hVs, hV, G, hG⟩ := exists_chunkEmbedding hS A
  obtain ⟨P, hP⟩ := exists_projectiveModel hS hB hBe D
  obtain ⟨hB', hBe'⟩ := diagram_isCombinatorial hS D hB hBe hP
  let j := toEnrichedLocalization i ψ
  let Cw := enrichedLocalization i ψ
  let g := tensorMap j (𝟙 D)
  let Θ {X : EnrichedCat.{w,u,w} S} (φ : L.obj X ⟶ L.obj A) :
      BifibrantHom S hS X B := Quot.mk _ ⟨V, hV, φ ≫ L.map G⟩
  have hΘ {X : EnrichedCat.{w,u,w} S} (φ₁ φ₂ : L.obj X ⟶ L.obj A)
      (h : Θ φ₁ = Θ φ₂) : φ₁ = φ₂ := by
    obtain ⟨W', hW's, h₁, h₂, -, hrel⟩ := chunkHom_rel_of_eq hS hB hBe h
    let G' := G ≫ smallMap (bifibrantInclusion S h₁)
    have hG' (x y) : WeakEquivalence (G'.map x y) := by
      have := smallMap_bifibrantInclusion_map_weakEquivalence h₁ (G.obj x) (G.obj y)
      change WeakEquivalence (G.map x y ≫ _)
      infer_instance
    obtain ⟨hinj, -⟩ := fullyFaithful_classes hS G' hG' X
    refine @hinj φ₁ φ₂ ?_
    change φ₁ ≫ L.map (G ≫ _) = φ₂ ≫ L.map (G ≫ _)
    simpa only [Functor.map_comp, Category.assoc] using hrel
  have hΘpre {X X' : EnrichedCat.{w,u,w} S} (f : L.obj X' ⟶ L.obj X)
      (φ : L.obj X ⟶ L.obj A) : BifibrantHom.precomp hS f (Θ φ) = Θ (f ≫ φ) :=
    congrArg (Quot.mk _) (congrArg (ChunkHom.mk V hV) (Category.assoc _ _ _).symm)
  have : IsIso (L.map (tensorSwap C D)) := L.map_isIso (tensorSwapIso C D).hom
  have : IsIso (L.map (tensorSwapInv Cw D)) := L.map_isIso (tensorSwapIso Cw D).inv
  have hkey : BifibrantHom.precomp (B := B) hS (L.map g) =
      BifibrantHom.precomp hS (L.map (tensorSwap C D)) ∘
        BifibrantHom.precomp hS (L.map (tensorMap (𝟙 D) j)) ∘
          BifibrantHom.precomp hS (L.map (tensorSwapInv Cw D)) := by
    funext z
    simp only [Function.comp_apply, BifibrantHom.precomp_precomp, ← Functor.map_comp]
    exact congrArg (BifibrantHom.precomp hS · z) (congrArg L.map
      (by simpa only [Category.assoc] using tensorMap_eq_tensorSwap (D := D) j))
  have hmid : BifibrantHom.precomp hS (L.map (tensorMap (𝟙 D) j)) ∘
      compEvaluation hS hB hBe D hP Cw = compEvaluation hS hB hBe D hP C ∘
        BifibrantHom.precomp hS (L.map j) :=
    funext fun z ↦ (compEvaluation_precomp hS hB hBe D hP j z).symm
  have hEv := bijective_compEvaluation hS hB hBe D hP
  have hmidinj : Function.Injective
      (BifibrantHom.precomp (B := B) hS (L.map (tensorMap (𝟙 D) j))) := by
    refine Function.Injective.of_comp_right ?_ (hEv Cw).2
    rw [hmid]
    exact (hEv C).1.comp
      (bifibrantHom_precomp_localization_injective hS hB' hBe' i e he hi hwe ψ)
  have hinj : Function.Injective (BifibrantHom.precomp (B := B) hS (L.map g)) := by
    rw [hkey]
    exact (BifibrantHom.precomp_bijective hS _).1.comp
      (hmidinj.comp (BifibrantHom.precomp_bijective hS _).1)
  refine ⟨fun φ₁ φ₂ h ↦ hΘ _ _ (hinj ?_), ?_⟩
  · change L.map g ≫ φ₁ = L.map g ≫ φ₂ at h
    rw [hΘpre, hΘpre, h]
  ext χ
  constructor
  · rintro ⟨φ, rfl⟩
    have hg : L.map g = L.map (toEnrichedLocalization i (tensorFamily ψ D)) ≫
        L.map (tensorLocalizationMap i ψ D) := by
      rw [← Functor.map_comp, toEnrichedLocalization_tensorLocalizationMap]
    have hm : L.map g ≫ φ ∈ Set.range (fun χ' : L.obj (enrichedLocalization i
        (tensorFamily ψ D)) ⟶ L.obj A ↦
          L.map (toEnrichedLocalization i (tensorFamily ψ D)) ≫ χ') :=
      ⟨L.map (tensorLocalizationMap i ψ D) ≫ φ, by dsimp only; rw [hg, Category.assoc]⟩
    have : IsCofibrant (walkingArrow.{w} (𝟙_ S)) := isCofibrant_walkingArrow hS
    rw [enrichedLocalization_precomp_range hW hS.enrichedModel_isLeftProper
      hS.enrichedModel_enrichedInvertibility i e he (tensorFamily ψ D)] at hm
    exact hm
  · intro hχ
    let x : ChunkHom S hS (tensorObj C D) B := ⟨V, hV, χ ≫ L.map G⟩
    have hx : x.Inverts hS (tensorFamily ψ D) := fun q ↦
      (isIso_inducedHoFunctor_comp_map_iff_of_map hW χ G hG _).2 (hχ q)
    let x' := BifibrantHom.precomp hS (L.map (tensorSwapInv C D)) (Quot.mk _ x)
    obtain ⟨y, hy⟩ := (hEv C).2 x'
    obtain ⟨y₀, rfl⟩ := Quot.exists_rep y
    have hrel := chunkHom_rel_of_eq hS hB hBe hy
    have hinv' : (compEvaluationRep hS hB hBe D hP y₀).Inverts hS
        (fun q : W × D ↦ ψ q.1 ≫ productSlice C q.2) := by
      refine (hrel.inverts_iff hS _).2 fun q ↦ ?_
      change IsIso ((inducedHoFunctor hW (L.map (tensorSwapInv C D) ≫ χ ≫ L.map G)).map _)
      rw [isIso_inducedHoFunctor_map_comp_iff hW, Category.assoc, productSlice_tensorSwapInv]
      exact hx q
    obtain ⟨y', hy'⟩ := bifibrantHom_precomp_localization_exists hS i e he hi hwe ψ y₀
      (evaluationReflectsInverting_aux hS hB hBe D hP C ψ y₀ hinv')
    obtain ⟨z₀, hz₀⟩ := Quot.exists_rep
      (BifibrantHom.precomp hS (L.map (tensorSwap Cw D)) (compEvaluation hS hB hBe D hP Cw y'))
    have hz : BifibrantHom.precomp hS (L.map g) (Quot.mk _ z₀) = Quot.mk _ x := by
      rw [hz₀, BifibrantHom.precomp_precomp, ← Functor.map_comp,
        show g ≫ tensorSwap Cw D = tensorSwap C D ≫ tensorMap (𝟙 D) j from
          tensorMap_tensorSwap j, Functor.map_comp, ← BifibrantHom.precomp_precomp,
        ← Function.comp_apply (f := BifibrantHom.precomp hS _)
          (g := compEvaluation hS _ _ _ _ _),
        hmid, Function.comp_apply, hy', hy, BifibrantHom.precomp_precomp, ← Functor.map_comp,
        tensorSwap_tensorSwapInv, CategoryTheory.Functor.map_id, BifibrantHom.precomp_id]
    exact exists_comp_eq_of_precomp hS hB hBe hV G hG g
      (essSurj_forgetHo_tensorMap D j hess) χ z₀ hz

include he hi hwe in
/-- **HTT Lemma A.3.5.14**, under the instance arguments of Proposition A.3.4.13: the canonical
map `(C ⊗ D)[W'⁻¹] ⟶ C[W⁻¹] ⊗ D` is a weak equivalence. -/
theorem weakEquivalence_tensorLocalizationMap_excellent :
    letI := hS.enrichedModel
    WeakEquivalence (tensorLocalizationMap i ψ D) := by
  let := hS.enrichedModel
  have : IsCofibrant (walkingArrow.{w} (𝟙_ S)) := isCofibrant_walkingArrow hS
  exact (weakEquivalence_tensorLocalizationMap_iff hS.enrichedModel_weakEquivalences i ψ D
    hS.enrichedModel_isLeftProper hS.enrichedModel_enrichedInvertibility e he).2
    (tensorLocalizationTest_excellent hS i e he hi hwe ψ D)

end Lemma

/-! ### HTT Lemma A.3.5.14 with only the hypotheses needed to state it -/

section Headline

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal]

/-- **HTT Lemma A.3.5.14.** Let `S` be an excellent model category, and attach the walking arrow
as in HTT Section A.3.5: `i : [1]_S ⟶ E` is a cofibration and `[1]_S ⟶ [1]_S^≃` factors as `i`
followed by a weak equivalence `e`. Then for all small `S`-enriched categories `C` and `D` and
every family `ψ` of morphisms of `C`, the canonical map `(C ⊗ D)[W'⁻¹] ⟶ C[W⁻¹] ⊗ D` is a weak
equivalence, where `W'` is the family of the morphisms `w ⊗ id_d`.

The instance arguments are those needed to state the lemma (for the localization and for the
model structure of Proposition A.3.2.4); they follow from the excellence of `S`. -/
theorem weakEquivalence_tensorLocalizationMap (hS : IsExcellentModelCategory S)
    {E : EnrichedCat.{w,u,w} S} (i : walkingArrow (𝟙_ S) ⟶ E) (e : E ⟶ walkingIsomorphism S)
    (he : i ≫ e = walkingArrowToIsomorphism S)
    (hi : letI := hS.enrichedModel; Cofibration i)
    (hwe : letI := hS.enrichedModel; WeakEquivalence e)
    {C : EnrichedCat.{w,u,w} S} {W : Type w} (ψ : W → (walkingArrow (𝟙_ S) ⟶ C))
    (D : EnrichedCat.{w,u,w} S) :
    letI := hS.enrichedModel
    WeakEquivalence (tensorLocalizationMap i ψ D) := by
  have := hS.isMonoidalModelCategory
  have := hS.hasLimitsOfSize
  have := hS.hasLimitsOfSize₀
  let : MonoidalClosed S := ((monoidalClosed_iff_tensorLeft_isLeftAdjoint S).2
    IsMonoidalModelCategory.tensorLeft_isLeftAdjoint).some
  exact weakEquivalence_tensorLocalizationMap_excellent hS i e he hi hwe ψ D

/-- **HTT Lemma A.3.5.14**, in the form `TensorLocalizationLemma`, for every excellent `S` and
every attachment `i` of the walking arrow. -/
theorem tensorLocalizationLemma (hS : IsExcellentModelCategory S)
    {E : EnrichedCat.{w,u,w} S} (i : walkingArrow (𝟙_ S) ⟶ E) :
    letI := hS.enrichedModel
    TensorLocalizationLemma S i :=
  fun hi e hwe he _ D _ ψ ↦ weakEquivalence_tensorLocalizationMap hS i e he hi hwe ψ D

end Headline

end

end HigherToposTheory.EnrichedModel
