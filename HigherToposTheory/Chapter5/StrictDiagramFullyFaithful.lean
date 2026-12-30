module

public import HigherToposTheory.Chapter5.StrictDiagramMappingSpaces
public import HigherToposTheory.Chapter4.CoherentRealizationProducts
public import HigherToposTheory.Chapter4.FullVertexImageFunctor
import all HigherToposTheory.Chapter4.CoherentRealizationProducts
import all HigherToposTheory.Chapter5.ProductPreservingDiagramSimplicial
import HigherToposTheory.Chapter3.OrdinaryNerveAttachmentComparison
import HigherToposTheory.Chapter4.MixedNerveInvariance
import HigherToposTheory.Chapter5.LocallySmallFunctorQuasicategories
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter6.SlicePresentability

/-!
# Evaluation of strict diagrams is fully faithful

Let `C` be a small category and let `P` be a small simplicial category with a simplicial functor
to strict diagrams of Kan complexes on `C`. Suppose that it is a weak equivalence on mapping spaces
and that the mapping spaces between its values are the derived ones (`IsDerivedHom`). Then the
evaluation functor from the coherent nerve of `P` to functors from the nerve of `C` to spaces is
fully faithful (`isFullyFaithful_eval`).

The proof factors the evaluation functor through a fully faithful functor from a small ∞-category
`M`. The latter comes from a cofibrant simplicial functor on the product of `C` with the coherent
realization of `M`. Its slices are cofibrant diagrams on `C`, and they are compared with the given
ones as functors of two variables.
-/

@[expose] public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory Limits MonoidalCategory Opposite
open HigherToposTheory.SimplicialPresheafDiagram SSet
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd)
open HigherToposTheory.NativeCoherentOpposite (O opHom)
open LeanFormalizations.Quasicategories.RightMappingComparison (realizedHomMap realizedHomMap_comp
  vertex vertex_map)

universe v u

namespace HigherToposTheory.StrictDiagram

noncomputable section

section Calculus

/-- In a string of three composable maps, if both composites of two consecutive maps are fully
faithful, then so is the first map. -/
theorem isFullyFaithful_of_comp {X Y Z W : SSet.{v}} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ W}
    (hfg : SimplicialMap.IsFullyFaithful (f ≫ g)) (hgh : SimplicialMap.IsFullyFaithful (g ≫ h)) :
    SimplicialMap.IsFullyFaithful f := by
  rw [SimplicialMap.isFullyFaithful_iff simplicialGeometricWeakEquivalences.Q] at hfg hgh ⊢
  intro x y
  let R := coherentRealization.{v}
  let w := coherentRealizationObjectsIso.{v}
  let Q := simplicialGeometricWeakEquivalences.{v}.Q
  let a := Q.map (realizedHomMap R w f (x := x) (y := y) rfl rfl)
  let b := Q.map (realizedHomMap R w g (x := f.app _ x) (y := f.app _ y) rfl rfl)
  let c := Q.map (realizedHomMap R w h (x := g.app _ (f.app _ x)) (y := g.app _ (f.app _ y))
    rfl rfl)
  have h₁ : IsIso (a ≫ b) := by
    have e : a ≫ b = Q.map (realizedHomMap R w (f ≫ g) (x := x) (y := y) rfl rfl) :=
      (Q.map_comp _ _).symm.trans (congrArg Q.map (realizedHomMap_comp R w rfl _ _ _ _ _ _))
    rw [e]
    exact hfg x y
  have h₂ : IsIso (b ≫ c) := by
    have e : b ≫ c = Q.map (realizedHomMap R w (g ≫ h) (x := f.app _ x) (y := f.app _ y)
        rfl rfl) :=
      (Q.map_comp _ _).symm.trans (congrArg Q.map (realizedHomMap_comp R w rfl _ _ _ _ _ _))
    rw [e]
    exact hgh (f.app _ x) (f.app _ y)
  have : IsSplitEpi b := IsSplitEpi.mk' ⟨inv (a ≫ b) ≫ a, by
    rw [Category.assoc, IsIso.inv_hom_id]⟩
  have : Mono b := mono_of_mono b c
  have : IsIso b := isIso_of_mono_of_isSplitEpi b
  exact (isIso_comp_right_iff a b).1 h₁

/-- Full faithfulness can be tested after restriction along fully faithful maps that cover every
pair of vertices. -/
theorem isFullyFaithful_of_cover {X Y : SSet.{v}} {f : X ⟶ Y}
    (H : ∀ x y : X.obj (op (.mk 0)), ∃ (Z : SSet.{v}) (j : Z ⟶ X) (a b : Z.obj (op (.mk 0))),
      j.app _ a = x ∧ j.app _ b = y ∧ SimplicialMap.IsFullyFaithful j ∧
        SimplicialMap.IsFullyFaithful (j ≫ f)) : SimplicialMap.IsFullyFaithful f := by
  rw [SimplicialMap.isFullyFaithful_iff simplicialGeometricWeakEquivalences.Q]
  intro x y
  obtain ⟨Z, j, a, b, rfl, rfl, hj, hjf⟩ := H x y
  rw [SimplicialMap.isFullyFaithful_iff simplicialGeometricWeakEquivalences.Q] at hj hjf
  let R := coherentRealization.{v}
  let w := coherentRealizationObjectsIso.{v}
  let Q := simplicialGeometricWeakEquivalences.{v}.Q
  let p := Q.map (realizedHomMap R w j (x := a) (y := b) rfl rfl)
  have hp : IsIso p := hj a b
  have h : IsIso (p ≫ Q.map (realizedHomMap R w f (x := j.app _ a) (y := j.app _ b) rfl rfl)) := by
    have e : p ≫ Q.map (realizedHomMap R w f (x := j.app _ a) (y := j.app _ b) rfl rfl) =
        Q.map (realizedHomMap R w (j ≫ f) (x := a) (y := b) rfl rfl) :=
      (Q.map_comp _ _).symm.trans (congrArg Q.map (realizedHomMap_comp R w rfl _ _ _ _ _ _))
    rw [e]
    exact hjf a b
  exact (isIso_comp_left_iff p _).1 h

/-- A map to the nerve of a simplicial category with Kan mapping spaces is fully faithful when its
adjunct is. -/
theorem isFullyFaithful_unit_comp_iff {K : SSet.{u}} {D : SmallSimplicialCategory.{u}}
    [∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex] (F : coherentRealization.obj K ⟶ D) :
    SimplicialMap.IsFullyFaithful
        (coherentRealizationAdjunction.unit.app K ≫ simplicialNerveFunctor.map F) ↔
      SimplicialFunctor.IsFullyFaithful F := by
  let g : K ⟶ simplicialNerveFunctor.obj D :=
    coherentRealizationAdjunction.unit.app K ≫ simplicialNerveFunctor.map F
  have e : coherentRealization.map g ≫ coherentRealizationAdjunction.counit.app D = F :=
    (coherentRealizationAdjunction.homEquiv_counit K D g).symm.trans
      ((coherentRealizationAdjunction.homEquiv K D).symm_apply_apply F)
  have h := (SimplicialFunctor.postcomp_geometricEquivalence_iff (coherentRealization.map g)
    (coherentRealizationAdjunction.counit.app D) (coherentNerveCounit_isGeometricEquivalence D)).1
  exact h.symm.trans (Iff.of_eq (congrArg (fun G : coherentRealization.obj K ⟶ D ↦
    SimplicialFunctor.IsFullyFaithful G) e))

end Calculus

attribute [local instance 3000] kanEnrichment kanEnriched

local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

local instance (J : Type u) [SmallCategory J] : EnrichedOrdinaryCategory SSet.{u} (J ⥤ SSet.{u}) :=
  Enriched.FunctorCategory.enrichedOrdinaryCategory SSet.{u} SSet.{u} J

variable {C : Type u} [SmallCategory C] {P Q : SmallSimplicialCategory.{u}}

/-- The covariant diagram of two variables given by a family of strict diagrams. -/
def toCov (σ : EnrichedFunctor SSet.{u} P (KanDiagram C)) : CovDiagram (Prod C P) :=
  .ofFunctor (forgetKan (uncurried σ))

theorem toCov_isKan (σ : EnrichedFunctor SSet.{u} P (KanDiagram C)) : (toCov σ).IsKan :=
  fun x ↦ ((uncurried σ).obj x).property

/-- The functor from `K` to diagrams of spaces given by a family of strict diagrams over `P` and a
map from `K` to the nerve of `P`. -/
def familyMap {K : SSet.{u}} (k : K ⟶ simplicialNerveFunctor.obj P)
    (σ : EnrichedFunctor SSet.{u} P (KanDiagram C)) :
    (SSet.uliftFunctor.{u + 1, u}).obj K ⟶
      functorSimplicialSet ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)) spaces.{u} :=
  (SSet.uliftFunctor.{u + 1, u}).map k ≫ liftedSimplicialNerveMap σ ≫ evalMap C

/-- The map to the nerve of the product with `C` given by a map to the nerve of `P`. -/
def productNerve (C : Type u) [SmallCategory C] {K : SSet.{u}}
    (k : K ⟶ simplicialNerveFunctor.obj P) :
    nerve C ⊗ K ⟶ simplicialNerveFunctor.obj (Prod C P) :=
  (nerveToDiscreteSimplicialNerve C ⊗ₘ k) ≫ (coherentNerveProductIso _ _).hom

theorem productNerve_π₁ {K : SSet.{u}} (k : K ⟶ simplicialNerveFunctor.obj P) :
    productNerve C k ≫ simplicialNerveFunctor.map (SimplicialCategoryProduct.π₁ _ _) =
      fst _ _ ≫ nerveToDiscreteSimplicialNerve C := by
  rw [productNerve, Category.assoc, coherentNerveProductIso_π₁,
    CartesianMonoidalCategory.tensorHom_fst]

theorem productNerve_π₂ {K : SSet.{u}} (k : K ⟶ simplicialNerveFunctor.obj P) :
    productNerve C k ≫ simplicialNerveFunctor.map (SimplicialCategoryProduct.π₂ _ _) =
      snd _ _ ≫ k := by
  rw [productNerve, Category.assoc, coherentNerveProductIso_π₂,
    CartesianMonoidalCategory.tensorHom_snd]

theorem classify_toCov {K : SSet.{u}} (k : K ⟶ simplicialNerveFunctor.obj P)
    (σ : EnrichedFunctor SSet.{u} P (KanDiagram C)) :
    (toCov σ).classify (productNerve C k) (toCov_isKan σ) =
      liftProduct _ _ ≫ MonoidalClosed.uncurry (familyMap k σ) := by
  have h : MonoidalClosed.uncurry (familyMap k σ) =
      (_ ◁ ((SSet.uliftFunctor.{u + 1, u}).map k ≫ liftedSimplicialNerveMap σ)) ≫
        evalNerve C := by
    rw [familyMap, ← Category.assoc]
    exact (MonoidalClosed.uncurry_natural_left _ (MonoidalClosed.curry (evalNerve C))).trans
      (congrArg (_ ≫ ·) (MonoidalClosed.uncurry_curry _))
  rw [h]
  exact uncurried_nerve σ k _ (productNerve_π₁ k) (productNerve_π₂ k)

/-- Comparison of maps to diagrams of spaces after evaluation. -/
theorem areHomotopic_iff_uncurry {K : SSet.{u}}
    (f g : (SSet.uliftFunctor.{u + 1, u}).obj K ⟶
      functorSimplicialSet ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)) spaces.{u}) :
    AreHomotopic f g ↔ AreHomotopic (liftProduct (nerve C) K ≫ MonoidalClosed.uncurry f)
      (liftProduct (nerve C) K ≫ MonoidalClosed.uncurry g) := by
  have h : AreHomotopic f g ↔
      AreHomotopic (MonoidalClosed.uncurry f) (MonoidalClosed.uncurry g) := by
    have : (functorSimplicialSet ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C))
      spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
    have h' := areLeftHomotopic_curry_iff (MonoidalClosed.uncurry f) (MonoidalClosed.uncurry g)
    have e := congrArg₂ AreLeftHomotopic (MonoidalClosed.curry_uncurry f)
      (MonoidalClosed.curry_uncurry g)
    exact (areHomotopic_iff_areLeftHomotopic f g).trans
      ((Iff.of_eq e).symm.trans <| h'.trans (areHomotopic_iff_areLeftHomotopic _ _).symm)
  refine h.trans ⟨fun k ↦ k.comp_left _, fun k ↦ ?_⟩
  have k' := k.comp_left (inv (liftProduct (nerve C) K))
  rwa [IsIso.inv_hom_id_assoc, IsIso.inv_hom_id_assoc] at k'

section Unit

variable {K : SSet.{u}}

private theorem productNerve_adjunct :
    (coherentRealizationAdjunction.homEquiv _ _).symm
        (productNerve C (coherentRealizationAdjunction.unit.app K)) =
      coherentRealizationProductComparison (nerve C) K ≫
        SimplicialCategoryProduct.map (coherentRealizationOrdinaryAugmentation C) (𝟙 _) := by
  apply BinaryFan.IsLimit.hom_ext (SimplicialCategoryProduct.isLimit _ _)
  · change _ ≫ SimplicialCategoryProduct.π₁ _ _ = _ ≫ SimplicialCategoryProduct.π₁ _ _
    rw [← Adjunction.homEquiv_naturality_right_symm, productNerve_π₁,
      Adjunction.homEquiv_naturality_left_symm, Category.assoc, SimplicialCategoryProduct.map_π₁,
      coherentRealizationProductComparison_π₁_assoc]
    rfl
  · change _ ≫ SimplicialCategoryProduct.π₂ _ _ = _ ≫ SimplicialCategoryProduct.π₂ _ _
    rw [← Adjunction.homEquiv_naturality_right_symm, productNerve_π₂,
      Adjunction.homEquiv_naturality_left_symm, Category.assoc, SimplicialCategoryProduct.map_π₂,
      coherentRealizationProductComparison_π₂_assoc, Category.comp_id]
    refine (congrArg _ ?_).trans (Category.comp_id _)
    rw [Adjunction.homEquiv_counit]
    exact coherentRealizationAdjunction.left_triangle_components K

private theorem adjunct_vertex {X : SSet.{u}} {B : SmallSimplicialCategory.{u}}
    (g : X ⟶ simplicialNerveFunctor.obj B) (x : X.obj (op (.mk 0))) :
    ((coherentRealizationAdjunction.homEquiv X B).symm g).obj
        (vertex coherentRealization coherentRealizationObjectsIso x) =
      coherentNerveVertexEquiv B (g.app _ x) := by
  rw [Adjunction.homEquiv_counit, coherentNerveVertexEquiv_apply]
  exact congrArg (coherentRealizationAdjunction.counit.app B).obj
    (vertex_map coherentRealization coherentRealizationObjectsIso g x)

private theorem productNerve_adjunct_surjective :
    Function.Surjective ((coherentRealizationAdjunction.homEquiv _ _).symm
      (productNerve C (coherentRealizationAdjunction.unit.app K))).obj := by
  rintro ⟨c, z⟩
  obtain ⟨a, rfl⟩ := coherentRealization_vertex_surjective K z
  let x : (nerve C ⊗ K).obj (op (.mk 0)) := (nerveEquiv.symm c, a)
  refine ⟨vertex coherentRealization coherentRealizationObjectsIso x, ?_⟩
  rw [adjunct_vertex]
  refine Prod.ext ?_ ?_
  · have h := coherentNerveVertexEquiv_naturality
      (SimplicialCategoryProduct.π₁ (discreteSimplicialCategory (Cat.of C))
        (coherentRealization.obj K))
      ((productNerve C (coherentRealizationAdjunction.unit.app K)).app _ x)
    refine h.symm.trans ((congrArg _ congr($(productNerve_π₁ (C := C)
      (coherentRealizationAdjunction.unit.app K)).app _ x)).trans ?_)
    rw [coherentNerveVertexEquiv_eval]
    rfl
  · have h := coherentNerveVertexEquiv_naturality
      (SimplicialCategoryProduct.π₂ (discreteSimplicialCategory (Cat.of C))
        (coherentRealization.obj K))
      ((productNerve C (coherentRealizationAdjunction.unit.app K)).app _ x)
    refine h.symm.trans ((congrArg _ congr($(productNerve_π₂ (C := C)
      (coherentRealizationAdjunction.unit.app K)).app _ x)).trans ?_)
    refine (adjunct_vertex (coherentRealizationAdjunction.unit.app K) a).symm.trans ?_
    have e : (coherentRealizationAdjunction.homEquiv K _).symm
        (coherentRealizationAdjunction.unit.app K) = 𝟙 _ := by
      rw [Adjunction.homEquiv_counit]
      exact coherentRealizationAdjunction.left_triangle_components K
    exact congrArg (fun F : coherentRealization.obj K ⟶ coherentRealization.obj K ↦
      F.obj (vertex coherentRealization coherentRealizationObjectsIso a)) e

private theorem productNerve_adjunct_equivalence :
    SimplicialFunctor.IsGeometricEquivalence ((coherentRealizationAdjunction.homEquiv _ _).symm
      (productNerve C (coherentRealizationAdjunction.unit.app K))) := by
  rw [productNerve_adjunct]
  refine (geometricEquivalence_comp_iff _ _ ?_).2
    (isGeometricEquivalence_coherentRealizationProductComparison _ _)
  refine productMap_geometricEquivalence _ _
    ((JoyalBergner.bergnerWeakEquivalences_iff _).1
      (coherentRealizationOrdinaryAugmentation_weakEquivalence (Cat.of C)))
    ((SimplicialFunctor.isGeometricEquivalence_iff _).2 ⟨?_, ?_⟩) ?_ fun x ↦ ⟨x, rfl⟩
  · rw [SimplicialFunctor.isFullyFaithful_iff_weakEquivalence]
    exact fun x y ↦ MorphismProperty.of_isIso _ (𝟙 (x ⟶[SSet.{u}] y))
  · exact Functor.essSurj_of_surj fun x ↦ ⟨x, rfl⟩
  · intro c
    refine ⟨vertex coherentRealization coherentRealizationObjectsIso
      (X := nerve C) (nerveEquiv.symm c), ?_⟩
    refine (adjunct_vertex (nerveToDiscreteSimplicialNerve C) _).trans ?_
    rw [coherentNerveVertexEquiv_eval]
    rfl

/-- Families over the coherent realization that define equivalent functors to diagrams of spaces
are equivalent as diagrams of two variables. -/
theorem hoEquiv_of_familyMap {σ τ : EnrichedFunctor SSet.{u} (coherentRealization.obj K)
      (KanDiagram C)}
    (h : AreHomotopic (familyMap (coherentRealizationAdjunction.unit.app K) σ)
      (familyMap (coherentRealizationAdjunction.unit.app K) τ)) :
    HoEquiv (toCov σ) (toCov τ) := by
  rw [areHomotopic_iff_uncurry, ← classify_toCov, ← classify_toCov] at h
  exact HoEquiv.of_classify _ productNerve_adjunct_equivalence productNerve_adjunct_surjective
    _ _ h

/-- Every functor from a small simplicial set to diagrams of spaces comes from a family of strict
diagrams over the coherent realization, given by the slices of a cofibrant diagram. -/
theorem exists_familyMap (b : (SSet.uliftFunctor.{u + 1, u}).obj K ⟶
      functorSimplicialSet ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)) spaces.{u}) :
    ∃ (Ψ : CovDiagram (Prod C (coherentRealization.obj K))) (_ : Ψ.IsCof) (hΨ : Ψ.IsKan),
      AreHomotopic (familyMap (coherentRealizationAdjunction.unit.app K)
        (sliceFunctor Ψ.toFunctor hΨ)) b := by
  obtain ⟨Ψ, hC, hΨ, h⟩ := exists_classify _ productNerve_adjunct_equivalence
    productNerve_adjunct_surjective (liftProduct (nerve C) K ≫ MonoidalClosed.uncurry b)
  refine ⟨Ψ, hC, hΨ, ?_⟩
  rw [areHomotopic_iff_uncurry, ← classify_toCov]
  have e : toCov (sliceFunctor Ψ.toFunctor hΨ) = Ψ :=
    congrArg (fun G ↦ CovDiagram.ofFunctor (forgetKan G)) (uncurried_sliceFunctor Ψ.toFunctor hΨ)
  refine AreHomotopic.trans ?_ h
  simp only [e]
  exact AreHomotopic.refl _

end Unit

section Comparison

theorem toCov_act (σ : EnrichedFunctor SSet.{u} P (KanDiagram C)) {c c' : C} {p q : P}
    {d : SimplexCategoryᵒᵖ} (f : c ⟶ c') (s : (p ⟶[SSet.{u}] q).obj d)
    (v : ((σ.obj p).obj.obj c).obj d) :
    (toCov σ).act (x := Prod.mk c p) (y := Prod.mk c' q) (Prod.arrow f s) v =
      ap (comp (F := (σ.obj p).obj) (G := (σ.obj q).obj) ((σ.map p q).app d s) c')
        (((σ.obj p).obj.map f).app d v) := by
  refine (CovDiagram.act_eq (toCov σ) (x := Prod.mk c p) (y := Prod.mk c' q) _ v).trans ?_
  refine (ap_smul (((act (σ.obj p).obj).map c c').app d f)
    (comp (F := (σ.obj p).obj) (G := (σ.obj q).obj) ((σ.map p q).app d s) c') v).trans ?_
  refine congrArg (ap _) ?_
  exact ap_curry ((ρ_ _).hom ≫ (σ.obj p).obj.map f) PUnit.unit v

variable {σ : EnrichedFunctor SSet.{u} P (KanDiagram C)} {X : CovDiagram (Prod C P)}
  (α : X ⟶ toCov σ)

/-- The component of a map to a family of strict diagrams at an object of the second variable. -/
def sliceMap (p : P) : slice X.toFunctor p ⟶ (σ.obj p).obj where
  app c := CovDiagram.comp α (Prod.mk c p)
  naturality c c' f := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro v
    refine (congrArg (fun k ↦ (CovDiagram.comp α (Prod.mk c' p)).app d k)
      (slice_map_app X p f v)).trans ?_
    refine (CovDiagram.comp_act α (x := Prod.mk c p) (y := Prod.mk c' p) _ v).trans ?_
    refine (toCov_act σ f (one p d) _).trans ?_
    rw [map_one]
    refine (congrArg (fun k ↦ ap k _) (comp_one (σ.obj p).obj d c')).trans ?_
    exact ap_curry (ρ_ _).hom PUnit.unit _

theorem comp_whiskerLeft {F G H : C ⥤ SSet.{u}} (w : G ⟶ H) {d : SimplexCategoryᵒᵖ}
    (h : (F ⟶[SSet.{u}] G).obj d) (c : C) :
    comp ((eHomWhiskerLeft SSet.{u} F w).app d h) c =
      ((ihom (F.obj c)).map (w.app c)).app d (comp h c) :=
  congr($(ProductPreservingDiagramSimplicial.post_π (X := F) w c).app d h)

theorem comp_whiskerRight {F G H : C ⥤ SSet.{u}} (w : F ⟶ G) {d : SimplexCategoryᵒᵖ}
    (h : (G ⟶[SSet.{u}] H).obj d) (c : C) :
    comp ((eHomWhiskerRight SSet.{u} w H).app d h) c =
      ((MonoidalClosed.pre (w.app c)).app (H.obj c)).app d (comp h c) :=
  congr($(ProductPreservingDiagramSimplicial.pre_π w c (Z := H)).app d h)

theorem ap_pre {K L Y : SSet.{u}} (f : K ⟶ L) {d : SimplexCategoryᵒᵖ}
    (h : ((ihom L).obj Y).obj d) (t : K.obj d) :
    ap (((MonoidalClosed.pre f).app Y).app d h) t = ap h (f.app d t) :=
  congr($(MonoidalClosed.id_tensor_pre_app_comp_ev f Y).app d (t, h))

/-- The map on mapping spaces given by slices and the one of the family agree after composition
with the comparison maps. -/
theorem sliceHom_naturality (p q : P) :
    sliceHom X.toFunctor p q ≫ eHomWhiskerLeft SSet.{u} (slice X.toFunctor p) (sliceMap α q) =
      (show (p ⟶[SSet.{u}] q) ⟶ ((σ.obj p).obj ⟶[SSet.{u}] (σ.obj q).obj) from σ.map p q) ≫
        eHomWhiskerRight SSet.{u} (sliceMap α p) (σ.obj q).obj := by
  refine end_.hom_ext (F := Enriched.FunctorCategory.diagram SSet.{u} (slice X.toFunctor p)
    (σ.obj q).obj) fun c ↦ hom_ext_ap fun d s t ↦ ?_
  change ap (comp ((eHomWhiskerLeft SSet.{u} (slice X.toFunctor p) (sliceMap α q)).app d
      ((sliceHom X.toFunctor p q).app d s)) c) t =
    ap (comp ((eHomWhiskerRight SSet.{u} (sliceMap α p) (σ.obj q).obj).app d
      ((σ.map p q).app d s)) c) t
  rw [comp_whiskerLeft, comp_whiskerRight]
  refine (ap_map _ _ _).trans (Eq.trans ?_ (ap_pre _ _ _).symm)
  rw [comp_sliceHom]
  have h₁ := CovDiagram.act_eq X (x := Prod.mk c p) (y := Prod.mk c q) (Prod.arrow (𝟙 c) s) t
  refine (congrArg (((sliceMap α q).app c).app d) h₁.symm).trans ?_
  refine (CovDiagram.comp_act α (x := Prod.mk c p) (y := Prod.mk c q)
    (Prod.arrow (𝟙 c) s) t).trans ((toCov_act σ (𝟙 c) s _).trans ?_)
  rw [(σ.obj p).obj.map_id]
  rfl

end Comparison

section Main

/-- The mapping space into `G` sends weak equivalences from cofibrant diagrams of Kan complexes to
`F` to weak equivalences. This holds when `F` is projectively cofibrant and `G` has Kan values. -/
def IsDerivedHom (F G : C ⥤ SSet.{u}) : Prop :=
  ∀ ⦃X : C ⥤ SSet.{u}⦄ (w : X ⟶ F), IsCofDiagram X → (∀ c, (X.obj c).KanComplex) →
    IsPointwise w → simplicialGeometricWeakEquivalences (eHomWhiskerRight SSet.{u} w G)

theorem IsDerivedHom.of_isCofDiagram {F G : C ⥤ SSet.{u}} (hF : IsCofDiagram F)
    (hG : ∀ c, (G.obj c).KanComplex) : IsDerivedHom F G :=
  fun _ w hX _ hw ↦ weakEquivalence_eHomWhiskerRight hX hF hG w hw

private theorem twoOfThree : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

/-- Two families of strict diagrams that are equivalent as diagrams of two variables, and whose
mapping spaces compute derived mapping spaces, are fully faithful together. -/
theorem weakEquivalence_map_of_hoEquiv {σ τ : EnrichedFunctor SSet.{u} P (KanDiagram C)}
    (h : HoEquiv (toCov σ) (toCov τ))
    (hσ : ∀ p q, IsDerivedHom (σ.obj p).obj (σ.obj q).obj)
    (hτ : ∀ p q, IsDerivedHom (τ.obj p).obj (τ.obj q).obj)
    (hm : ∀ p q, simplicialGeometricWeakEquivalences (σ.map p q)) (p q : P) :
    simplicialGeometricWeakEquivalences (τ.map p q) := by
  have := twoOfThree.{u}
  obtain ⟨X, α, β, hX, hXK, hα, hβ⟩ := h.exists_span (toCov_isKan σ) (toCov_isKan τ)
  have hs (r : P) : IsCofDiagram (slice X.toFunctor r) := hX.slice r
  have hK (r : P) (c : C) : ((slice X.toFunctor r).obj c).KanComplex := hXK _
  have hα' (r : P) : IsPointwise (sliceMap α r) := fun c ↦ hα (op (Prod.mk c r))
  have hβ' (r : P) : IsPointwise (sliceMap β r) := fun c ↦ hβ (op (Prod.mk c r))
  have key {ρ : EnrichedFunctor SSet.{u} P (KanDiagram C)} (γ : X ⟶ toCov ρ)
      (hγ : ∀ r, IsPointwise (sliceMap γ r))
      (hρ : ∀ p q, IsDerivedHom (ρ.obj p).obj (ρ.obj q).obj) :
      simplicialGeometricWeakEquivalences (ρ.map p q) ↔
        simplicialGeometricWeakEquivalences (sliceHom X.toFunctor p q) := by
    have h₁ := weakEquivalence_eHomWhiskerLeft (hs p) (sliceMap γ q) (hK q)
      (ρ.obj q).property (hγ q)
    have h₂ := hρ p q (sliceMap γ p) (hs p) (hK p) (hγ p)
    have e := sliceHom_naturality γ p q
    refine (simplicialGeometricWeakEquivalences.postcomp_iff _ _ h₂).symm.trans
      (Iff.trans ?_ (simplicialGeometricWeakEquivalences.postcomp_iff _ _ h₁))
    exact Iff.of_eq (congrArg _ e.symm)
  exact (key β hβ' hτ).2 ((key α hα' hσ).1 (hm p q))

private theorem locallySmall_target (x y : (functorSimplicialSet
      ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)) spaces.{u}).obj (op (.mk 0))) :
    IsEssentiallySmallSpace.{u} (rightMappingSpace x y) := by
  have : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
  exact locallySmall_functorQuasicategory
    ⟨_, fun _ ↦ Small.mk' Equiv.ulift, this, 𝟙 _, categoricalEquivalences.of_isIso _⟩
    locallySmall_spaces x y

/-- The coherent nerve of a small simplicial category with Kan mapping spaces is an ∞-category. -/
theorem nerveQuasicategory (D : SmallSimplicialCategory.{u})
    [hD : ∀ p q : D, (p ⟶[SSet.{u}] q).KanComplex] :
    (simplicialNerveFunctor.obj D).Quasicategory :=
  @CategoryTheory.SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u} D) _ _ hD

private theorem quasicategory_of_iso' {X Y : SSet.{v}} [X.Quasicategory] (e : X ≅ Y) :
    Y.Quasicategory where
  hornFilling' _ _ σ₀ h₀ hₙ := by
    obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling h₀ hₙ (σ₀ ≫ e.inv)
    exact ⟨σ ≫ e.hom, by rw [← Category.assoc, ← hσ, Category.assoc, e.inv_hom_id,
      Category.comp_id]⟩

/-- A map from a small ∞-category to a locally small one factors, up to homotopy, through a fully
faithful map from a small ∞-category. -/
private theorem exists_small_factorization {K : SSet.{u}} {T : SSet.{u + 1}} [T.Quasicategory]
    (hT : ∀ x y : T.obj (op (.mk 0)),
      IsEssentiallySmallSpace.{u} (rightMappingSpace x y))
    (b : (SSet.uliftFunctor.{u + 1, u}).obj K ⟶ T) :
    ∃ (M : SSet.{u}) (_ : M.Quasicategory) (e : K ⟶ M)
      (m : (SSet.uliftFunctor.{u + 1, u}).obj M ⟶ T), SimplicialMap.IsFullyFaithful m ∧
        AreHomotopic ((SSet.uliftFunctor.{u + 1, u}).map e ≫ m) b := by
  let S : Set (T.obj (op (.mk 0))) := Set.range (b.app (op (.mk 0)))
  have : Small.{u} S := by
    have : Small.{u} (((SSet.uliftFunctor.{u + 1, u}).obj K).obj (op (.mk 0))) :=
      Small.mk' Equiv.ulift
    exact small_range _
  obtain ⟨D, hD, hDq, f, hf⟩ :=
    (locallySmallQuasicategory_iff_fullSubcategory_essentiallySmall T).1 hT S this
  have : FunctorToTypes.Small.{u} D := hD
  let i := simplicialShrinkLiftIso D
  let M := FunctorToTypes.shrink.{u} D
  have hM : ((SSet.uliftFunctor.{u + 1, u}).obj M).Quasicategory :=
    quasicategory_of_iso' i.symm
  let m₀ : (SSet.uliftFunctor.{u + 1, u}).obj M ⟶ (fullVertexImage b : SSet.{u + 1}) := i.hom ≫ f
  have hm₀ : categoricalEquivalences m₀ :=
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) hf
  obtain ⟨g, -, hg⟩ := (categoricalEquivalences_iff_exists_inverse m₀).1 hm₀
  refine ⟨M, (LeanFormalizations.Quasicategories.quasicategory_ulift_iff M).1 hM,
    LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.preimage
      (toFullVertexImage b ≫ g), m₀ ≫ (fullVertexImage b).ι,
    ?_, ?_⟩
  · exact ((SimplicialMap.isGeometricEquivalence_iff m₀).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hm₀)).1.comp
        (isFullyFaithful_fullSubcategory_ι _)
  · rw [LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.map_preimage]
    have h := (((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hg).comp_left
      (toFullVertexImage b)).comp_right (fullVertexImage b).ι
    simp only [Category.assoc, Category.comp_id, toFullVertexImage_ι] at h ⊢
    exact h

/-- Let `P` be a small simplicial category with Kan mapping spaces and let `σ` be a simplicial
functor from `P` to strict diagrams of Kan complexes that is a weak equivalence on mapping spaces.
If the mapping spaces between the values of `σ` compute derived mapping spaces, then the functor
from the nerve of `P` to diagrams of spaces is fully faithful. -/
theorem isFullyFaithful_eval [∀ p q : P, (p ⟶[SSet.{u}] q).KanComplex]
    (σ : EnrichedFunctor SSet.{u} P (KanDiagram C))
    (hσ : ∀ p q, simplicialGeometricWeakEquivalences (σ.map p q))
    (hd : ∀ p q, IsDerivedHom (σ.obj p).obj (σ.obj q).obj) :
    SimplicialMap.IsFullyFaithful (liftedSimplicialNerveMap σ ≫ evalMap C) := by
  let K := simplicialNerveFunctor.obj P
  let T := functorSimplicialSet ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)) spaces.{u}
  let L := SSet.uliftFunctor.{u + 1, u}
  let unit (Z : SSet.{u}) := coherentRealizationAdjunction.unit.app Z
  have : T.Quasicategory := functorSimplicialSet_quasicategory _ _
  have hK : K.Quasicategory := nerveQuasicategory P
  have : (L.obj K).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff K).2 hK
  let ε := coherentRealizationAdjunction.counit.app P
  let σ₀ : EnrichedFunctor SSet.{u} (coherentRealization.obj K) (KanDiagram C) :=
    EnrichedFunctor.comp SSet.{u} ε σ
  have hσ₀ : familyMap (unit K) σ₀ = liftedSimplicialNerveMap σ ≫ evalMap C := by
    have h := coherentRealizationAdjunction.right_triangle_components P
    change (L.map (unit K)) ≫ liftedSimplicialNerveMap (EnrichedFunctor.comp SSet.{u} ε σ) ≫ _ = _
    rw [← liftedSimplicialNerveMap_precomp, Category.assoc, ← Functor.map_comp_assoc]
    refine (congrArg (fun k ↦ L.map k ≫ _) h).trans ?_
    exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id L _)).trans (Category.id_comp _)
  rw [← hσ₀]
  obtain ⟨M, hM, e, m, hm, hem⟩ := exists_small_factorization (locallySmall_target (C := C))
    (familyMap (unit K) σ₀)
  have : (L.obj M).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff M).2 hM
  obtain ⟨Ψ, hΨc, hΨ, hΨm⟩ := exists_familyMap m
  let τ : EnrichedFunctor SSet.{u} (coherentRealization.obj M) (KanDiagram C) :=
    sliceFunctor Ψ.toFunctor hΨ
  have hτc (p : coherentRealization.obj M) : IsCofDiagram (τ.obj p).obj := hΨc.slice p
  let e' := coherentRealization.map e
  let σ₁ : EnrichedFunctor SSet.{u} (coherentRealization.obj K) (KanDiagram C) :=
    EnrichedFunctor.comp SSet.{u} e' τ
  have hσ₁ : familyMap (unit K) σ₁ = L.map e ≫ familyMap (unit M) τ := by
    change (L.map (unit K)) ≫ liftedSimplicialNerveMap (EnrichedFunctor.comp SSet.{u} e' τ) ≫ _ = _
    rw [← liftedSimplicialNerveMap_precomp, Category.assoc, ← Functor.map_comp_assoc]
    refine (congrArg (fun k ↦ L.map k ≫ _)
      (coherentRealizationAdjunction.unit.naturality e).symm).trans ?_
    rw [Functor.map_comp, Category.assoc]
    rfl
  have hho : HoEquiv (toCov σ₀) (toCov σ₁) := by
    refine hoEquiv_of_familyMap (hem.symm.trans ?_)
    rw [hσ₁]
    exact hΨm.symm.comp_left (L.map e)
  have hε (p q : coherentRealization.obj K) : simplicialGeometricWeakEquivalences (ε.map p q) :=
    (SimplicialFunctor.isFullyFaithful_iff_weakEquivalence ε).1
      ((SimplicialFunctor.isGeometricEquivalence_iff ε).1
        (coherentNerveCounit_isGeometricEquivalence P)).1 p q
  have hσ₁m (p q) : simplicialGeometricWeakEquivalences (σ₁.map p q) :=
    weakEquivalence_map_of_hoEquiv hho (fun p q ↦ hd _ _)
      (fun p q ↦ .of_isCofDiagram (hτc _) (τ.obj _).property)
      (fun p q ↦ simplicialGeometricWeakEquivalences.comp_mem _ _ (hε p q) (hσ _ _)) p q
  let D := family τ.obj
  have hD (x y : D) : (x ⟶[SSet.{u}] y).KanComplex :=
    kanComplex_eHom (hτc x) (τ.obj y).property
  let τ' : coherentRealization.obj M ⟶ D :=
    { obj := fun x ↦ x
      map := fun x y ↦ τ.map x y
      map_id := τ.map_id
      map_comp := τ.map_comp }
  have hτ' : EnrichedFunctor.comp SSet.{u} τ' (familyInclusion τ.obj) = τ :=
    EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun x y ↦ by
      change (τ.map x y ≫ 𝟙 _) ≫ 𝟙 _ = τ.map x y
      rw [Category.comp_id, Category.comp_id]
  let s : M ⟶ simplicialNerveFunctor.obj D := unit M ≫ simplicialNerveFunctor.map τ'
  have hes : SimplicialMap.IsFullyFaithful (e ≫ s) := by
    have h : e ≫ s = unit K ≫ simplicialNerveFunctor.map (e' ≫ τ') := by
      rw [Functor.map_comp, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ simplicialNerveFunctor.map τ')
        (coherentRealizationAdjunction.unit.naturality e)
    rw [h, isFullyFaithful_unit_comp_iff, SimplicialFunctor.isFullyFaithful_iff_weakEquivalence]
    exact hσ₁m
  have : (simplicialNerveFunctor.obj D).Quasicategory := nerveQuasicategory D
  have : ((𝟭 SSet.{u}).obj K).Quasicategory := hK
  have h₁ : SimplicialMap.IsFullyFaithful (L.map e ≫ L.map s) := by
    rw [← Functor.map_comp]
    exact (isFullyFaithful_ulift_iff (e ≫ s)).2 hes
  have h₂ : SimplicialMap.IsFullyFaithful
      (L.map s ≫ liftedSimplicialNerveMap (familyInclusion τ.obj) ≫ evalMap C) := by
    have h : L.map s ≫ liftedSimplicialNerveMap (familyInclusion τ.obj) ≫ evalMap C =
        familyMap (unit M) τ := by
      rw [Functor.map_comp, Category.assoc,
        ← Category.assoc (L.map (simplicialNerveFunctor.map τ')),
        liftedSimplicialNerveMap_precomp, hτ']
      rfl
    rw [h]
    exact isFullyFaithful_of_areHomotopic hΨm.symm hm
  exact isFullyFaithful_of_areHomotopic hem ((isFullyFaithful_of_comp h₁ h₂).comp hm)

end Main

end

end HigherToposTheory.StrictDiagram
