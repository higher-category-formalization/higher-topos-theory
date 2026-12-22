module

public import HigherToposTheory.Chapter1.BousfieldLocalizationExistence
public import HigherToposTheory.Chapter1.EnrichedQuillenEquivalence

import all HigherToposTheory.Chapter1.BousfieldLocalizationExistence
import all HigherToposTheory.Chapter1.BousfieldLocalizationGenerators
import HigherToposTheory.Chapter1.SimplicialQuillenAdjunctionCriterion
import HigherToposTheory.Chapter1.SmallObjectPreservation
import HigherToposTheory.Chapter1.SmithAccessibleArrowClasses
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Presentable.Comma

/-!
# The localization determined by a Quillen adjunction

[HTT Corollary A.3.7.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=931),
April 2017, printed pp. 913–914. Let `F ⊣ G` be a simplicial Quillen adjunction from `C` to `D`,
with `C` left proper and both model categories combinatorial.

* `C` has a second left proper combinatorial simplicial model structure, with the same
  cofibrations, whose weak equivalences are the maps inverted by the left derived functor of `F`.
* `F ⊣ G` is also a Quillen adjunction from this model category to `D`.
* If the right derived functor of `G` is fully faithful, the new Quillen adjunction is a Quillen
  equivalence.

The proof does not pass to the underlying `∞`-categories. Let `S` be the class of all maps
inverted by the left derived functor. For `Z` fibrant in `D` the object `G Z` is `S`-local, and
these objects detect the maps in `S`. So `S` is its own class of `S`-equivalences. It is accessible
because, for an accessible cofibrant replacement `R`, it is the inverse image under `R ⋙ F` of the
weak equivalences of `D`. The localization at the class `S`, which need not be small, then exists by
`exists_bousfieldLocalization_of_accessible`.
-/

public section

open CategoryTheory CategoryTheory.Functor Limits Cardinal HomotopicalAlgebra MorphismProperty

universe w s v v' u u'

namespace HigherToposTheory

noncomputable section

local notation "Q[" C "]" => MorphismProperty.Q (weakEquivalences C)

section Derived

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [original : ModelCategory C] [target : ModelCategory D] {F : C ⥤ D} {G : D ⥤ C} {adj : F ⊣ G}

/-- The maps which the total left derived functor of a Quillen adjunction carries to
isomorphisms in the homotopy category of the target. -/
@[expose] def IsQuillenAdjunction.leftDerivedInverted (h : IsQuillenAdjunction adj) :
    MorphismProperty C :=
  fun _ _ f ↦ IsIso (h.leftDerived.map (Q[C].map f))

variable (h : IsQuillenAdjunction adj)

namespace IsQuillenAdjunction

instance : h.leftDerivedInverted.HasTwoOutOfThreeProperty :=
  inferInstanceAs (((isomorphisms _).inverseImage
    (Q[C] ⋙ h.leftDerived)).HasTwoOutOfThreeProperty)

/-- The original weak equivalences are inverted by the left derived functor. -/
theorem weakEquivalences_le_leftDerivedInverted :
    weakEquivalences C ≤ h.leftDerivedInverted := by
  intro _ _ f hf
  have : IsIso (Q[C].map f) := Localization.inverts _ _ f hf
  exact h.leftDerived.map_isIso _

/-- Between cofibrant objects, a map is inverted by the left derived functor exactly when the
left adjoint carries it to a weak equivalence. -/
theorem leftDerivedInverted_iff_of_cofibrant {X Y : C} [IsCofibrant X] [IsCofibrant Y]
    (f : X ⟶ Y) : h.leftDerivedInverted f ↔ WeakEquivalence (F.map f) := by
  have e : h.leftDerived.map (Q[C].map f) ≫ h.leftComparison.app Y =
      h.leftComparison.app X ≫ Q[D].map (F.map f) := h.leftComparison.naturality f
  rw [weakEquivalence_iff_localization_isIso, ← isIso_comp_left_iff (h.leftComparison.app X), ← e,
    isIso_comp_right_iff]
  rfl

/-- Replacing both ends of a map by weakly equivalent objects does not change whether the left
derived functor inverts it. -/
theorem leftDerivedInverted_iff_of_replacement {X Y X' Y' : C} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (p : X' ⟶ X) (q : Y' ⟶ Y) [WeakEquivalence p] [WeakEquivalence q] (e : f' ≫ q = p ≫ f) :
    h.leftDerivedInverted f' ↔ h.leftDerivedInverted f := by
  let W := h.leftDerivedInverted
  have hp : W p := h.weakEquivalences_le_leftDerivedInverted _ (mem_weakEquivalences p)
  have hq : W q := h.weakEquivalences_le_leftDerivedInverted _ (mem_weakEquivalences q)
  exact ⟨fun hf ↦ W.of_precomp p f hp (e ▸ W.comp_mem _ _ hf hq),
    fun hf ↦ W.of_postcomp f' q hq (e ▸ W.comp_mem _ _ hp hf)⟩

/-- The derived counit at a fibrant object `Y` compares the image of a map `X ⟶ G Y` under the
left derived functor with the adjoint map `F X ⟶ Y`. -/
theorem leftDerived_map_comp_counit {X : C} {Y : D} (f : X ⟶ G.obj Y) :
    h.leftDerived.map (Q[C].map f) ≫ h.leftDerived.map (h.rightComparison.app Y) ≫
      h.derivedAdjunction.counit.app (Q[D].obj Y) =
        h.leftComparison.app X ≫ Q[D].map ((adj.homEquiv X Y).symm f) := by
  have e := h.derived_homEquiv ((adj.homEquiv X Y).symm f)
  rw [Equiv.apply_symm_apply, ← Equiv.eq_symm_apply,
    h.derivedAdjunction.homEquiv_counit, Functor.map_comp, Category.assoc] at e
  exact e.symm

/-- Suppose the right derived functor is fully faithful. Then for `X` cofibrant and `Y` fibrant,
a map `X ⟶ G Y` is inverted by the left derived functor exactly when its adjoint `F X ⟶ Y` is a
weak equivalence. -/
theorem leftDerivedInverted_iff_homEquiv_symm [h.rightDerived.Full] [h.rightDerived.Faithful]
    {X : C} {Y : D} [IsCofibrant X] [IsFibrant Y] (f : X ⟶ G.obj Y) :
    h.leftDerivedInverted f ↔ WeakEquivalence ((adj.homEquiv X Y).symm f) := by
  rw [weakEquivalence_iff_localization_isIso, ← isIso_comp_left_iff (h.leftComparison.app X),
    ← h.leftDerived_map_comp_counit, isIso_comp_right_iff]
  rfl

/-- The right derived functor is fully faithful if, for `X` cofibrant and `Y` fibrant, the adjoint
`F X ⟶ Y` of each weak equivalence `X ⟶ G Y` is a weak equivalence. -/
theorem rightDerived_full_and_faithful
    (hw : ∀ (X : C) (Y : D) [IsCofibrant X] [IsFibrant Y] (f : X ⟶ G.obj Y),
      WeakEquivalence f → WeakEquivalence ((adj.homEquiv X Y).symm f)) :
    h.rightDerived.Full ∧ h.rightDerived.Faithful := by
  have hY (Y : D) [IsFibrant Y] : IsIso (h.derivedAdjunction.counit.app (Q[D].obj Y)) := by
    let p := CofibrantObject.HoCat.pResolutionObj (G.obj Y)
    have : IsIso (h.leftDerived.map (Q[C].map p)) :=
      h.weakEquivalences_le_leftDerivedInverted _ (mem_weakEquivalences p)
    have : IsIso (Q[D].map ((adj.homEquiv _ Y).symm p)) :=
      (weakEquivalence_iff_localization_isIso _).1 (hw _ Y p inferInstance)
    apply (isIso_comp_left_iff (h.leftDerived.map (h.rightComparison.app Y)) _).1
    apply (isIso_comp_left_iff (h.leftDerived.map (Q[C].map p)) _).1
    rw [h.leftDerived_map_comp_counit]
    infer_instance
  have (B : (weakEquivalences D).Localization) : IsIso (h.derivedAdjunction.counit.app B) := by
    let i := FibrantObject.HoCat.iResolutionObj (Q[D].objPreimage B)
    have : IsIso (Q[D].map i) := (weakEquivalence_iff_localization_isIso i).1 inferInstance
    exact (NatTrans.isIso_app_iff_of_iso _
      ((Q[D].objObjPreimageIso B).symm ≪≫ asIso (Q[D].map i))).2 (hY _)
  have : IsIso h.derivedAdjunction.counit := NatIso.isIso_of_isIso_app _
  let e := h.derivedAdjunction.fullyFaithfulROfIsIsoCounit
  exact ⟨e.full, e.faithful⟩

end IsQuillenAdjunction

/-! ### Transfer to a localization with these weak equivalences -/

variable (loc : LeftBousfieldLocalization C)

include h in
/-- **HTT Corollary A.3.7.10(2).** The adjunction stays Quillen when the source is replaced by a
localization whose weak equivalences are inverted by the left derived functor. -/
theorem IsQuillenAdjunction.of_le_leftDerivedInverted (hL : IsLeftProper C)
    (hW : modelWeakEquivalences loc.model ≤ h.leftDerivedInverted) :
    @IsQuillenAdjunction C D _ _ loc.model target F G adj :=
  (bousfieldQuillenTransfer h loc hL).1.2 hW

include h in
/-- **HTT Corollary A.3.7.10(3).** Suppose the right derived functor is fully faithful, and
the weak equivalences of a localization of the source are the maps inverted by the left derived
functor. Then the Quillen adjunction out of this localization is a Quillen equivalence. -/
theorem IsQuillenAdjunction.isEquivalence_leftDerived_of_eq_leftDerivedInverted
    [h.rightDerived.Full] [h.rightDerived.Faithful]
    (hW : modelWeakEquivalences loc.model = h.leftDerivedInverted)
    (q : @IsQuillenAdjunction C D _ _ loc.model target F G adj) :
    (@IsQuillenAdjunction.leftDerived C D _ _ loc.model target F G adj q).IsEquivalence := by
  refine (@IsQuillenAdjunction.left_isEquivalence_iff_criterion C D _ _ loc.model target
    F G adj q).2 ?_
  intro X Y hX _ f
  have hX' : @IsCofibrant C _ original.categoryWithCofibrations _ X :=
    ⟨by have := hX.mem; change modelCofibrations loc.model _ at this
        rwa [loc.cofibrations_eq] at this⟩
  rw [← h.leftDerivedInverted_iff_homEquiv_symm f, ← hW]
  let := loc.model
  exact weakEquivalence_iff f

end Derived

/-! ### The class of maps inverted by the left derived functor -/

section Enriched

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [original : ModelCategory C] [target : ModelCategory D]
  [EnrichedOrdinaryCategory SSet.{s} C] [EnrichedOrdinaryCategory SSet.{s} D]
  {F : C ⥤ D} {G : EnrichedFunctor SSet.{s} D C} {adj : F ⊣ enrichedUnderlying G}
  (h : IsQuillenAdjunction adj)
  (TC : SimplicialTensorCotensor (C := C)) (TD : SimplicialTensorCotensor (C := D))
  (hC : TC.IsModelCompatible) (hD : TD.IsModelCompatible)
  (hAdj : ∀ (X : C) (Z : D), IsIso (enrichedAdjunctionHom adj X Z))

include hAdj in
omit original target in
/-- A simplicial adjunction identifies precomposition with `F i` into `Z` and precomposition with
`i` into `G Z`. -/
private theorem precomp_map_rlp_iff {X Y : C} (i : X ⟶ Y) (Z : D) :
    (monomorphisms SSet.{s}).rlp (eHomWhiskerRight SSet.{s} (F.map i) Z) ↔
      (monomorphisms SSet.{s}).rlp (eHomWhiskerRight SSet.{s} i (G.obj Z)) := by
  have := hAdj Y Z
  have := hAdj X Z
  exact (monomorphisms SSet.{s}).rlp.arrow_mk_iso_iff
    (Arrow.isoMk (asIso (enrichedAdjunctionHom adj Y Z))
      (asIso (enrichedAdjunctionHom adj X Z)) (enrichedAdjunctionHom_precomp adj i Z).symm)

include hD hAdj in
/-- For `Z` fibrant, `G Z` is local for the maps inverted by the left derived functor of `F`. -/
theorem IsQuillenAdjunction.isFibrantMappingLocal_obj (Z : D) [IsFibrant (G.obj Z)]
    [IsFibrant Z] :
    IsFibrantMappingLocal TC hC (bousfieldGenerators h.leftDerivedInverted) (G.obj Z) := by
  rw [isFibrantMappingLocal_bousfieldGenerators_iff]
  intro A B f hf
  let r := CofibrantGeneratorReplacement.ofHom f
  apply (r.isIso_map_op_iff (derivedMappingInto TC hC (G.obj Z))).2
  apply (isIso_derivedMappingInto_map_iff TC hC (G.obj Z) r.hom).2
  have hr : WeakEquivalence (F.map r.hom) :=
    (h.leftDerivedInverted_iff_of_cofibrant r.hom).1
      ((h.leftDerivedInverted_iff_of_replacement r.left r.right r.square).2 hf)
  have ht : trivialCofibrations D (F.map r.hom) :=
    ⟨h.map_cofibration _ (mem_cofibrations r.hom), mem_weakEquivalences _⟩
  let : ModelCategory SSet.{s} := kanQuillenModelCategory
  exact (weakEquivalence_iff (eHomWhiskerRight SSet.{s} r.hom (G.obj Z))).1
    (weakOfRlp ((precomp_map_rlp_iff hAdj r.hom Z).1
      (TD.precomp_rlp_monomorphisms_of_trivialCofibration hD _ ht)))

include hD hAdj in
/-- The class `S` of maps inverted by the left derived functor of a simplicial Quillen adjunction
is its own class of `S`-equivalences. -/
theorem IsQuillenAdjunction.bousfieldWeakEquivalences_leftDerivedInverted (hL : IsLeftProper C) :
    bousfieldWeakEquivalences TC hC h.leftDerivedInverted = h.leftDerivedInverted := by
  refine le_antisymm ?_ (le_bousfieldWeakEquivalences TC hC _)
  intro X Y f hf
  let W := bousfieldWeakEquivalences TC hC h.leftDerivedInverted
  let r := CofibrantGeneratorReplacement.ofHom f
  have hw {U V : C} (g : U ⟶ V) [WeakEquivalence g] : W g :=
    weakEquivalences_le_bousfieldWeakEquivalences TC hC _ g (mem_weakEquivalences g)
  have hr : W r.hom := W.of_postcomp r.hom r.right (hw _)
    (r.square ▸ W.comp_mem _ _ (hw _) hf)
  refine (h.leftDerivedInverted_iff_of_replacement r.left r.right r.square).1
    ((h.leftDerivedInverted_iff_of_cofibrant r.hom).2 ?_)
  refine TD.weakEquivalence_of_precomp_rlp_monomorphisms hD _ fun Z hZ ↦ ?_
  have hGZ : IsFibrant (G.obj Z) := h.isFibrant_obj Z
  exact (precomp_map_rlp_iff hAdj r.hom Z).2
    ((isDerivedLocalEquivalence_iff_mapping_trivialKanFibration TC hC hL _ r.hom).1 hr _
      (h.isFibrantMappingLocal_obj TC TD hC hD hAdj Z))

end Enriched

/-! ### Accessibility -/

section Accessibility

private def fromPoint {C : Type u} [Category.{v} C] [HasInitial C] : C ⥤ Arrow C where
  obj X := Arrow.mk (initial.to X)
  map f := Arrow.homMk (𝟙 _) f (initial.hom_ext _ _)
  map_id _ := Arrow.hom_ext _ _ rfl rfl
  map_comp _ _ := Arrow.hom_ext _ _ (Category.id_comp _).symm rfl

private theorem fromPoint_isCardinalAccessible {C : Type u} [Category.{v} C] [HasInitial C]
    [HasColimitsOfSize.{w, w} C] (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    (fromPoint (C := C)).IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ := by
    let K := (Functor.const C).obj (⊥_ C)
    let : K.IsCardinalAccessible κ := inferInstance
    let := K.preservesColimitsOfShape_of_isCardinalAccessible κ J
    refine ⟨fun {_} ↦ ⟨fun {c} hc ↦ ⟨Comma.fstSndJointlyReflectColimit ?_ ?_⟩⟩⟩
    · change IsColimit (K.mapCocone c)
      exact isColimitOfPreserves K hc
    · change IsColimit ((𝟭 C).mapCocone c)
      exact isColimitOfPreserves (𝟭 C) hc

private theorem isLocallyPresentable_arrow (C : Type u) [Category.{v} C]
    [IsLocallyPresentable.{w} C] : IsLocallyPresentable.{w} (Arrow C) := by
  let : HasColimitsOfSize.{w, w} (Arrow C) := ⟨fun _ _ ↦ Arrow.hasColimitsOfShape⟩
  obtain ⟨σ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} C
  let : IsCardinalLocallyPresentable (Arrow C) σ := {}
  exact ⟨σ, inferInstance, inferInstance⟩

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [original : ModelCategory C] [target : ModelCategory D] {F : C ⥤ D} {G : D ⥤ C} {adj : F ⊣ G}

/-- For a Quillen adjunction between combinatorial model categories, the maps inverted by the left
derived functor form an accessible full subcategory of the category of arrows of the source. -/
theorem IsQuillenAdjunction.isAccessibleSubcategory_leftDerivedInverted
    [IsLocallyPresentable.{w} C] [IsLocallyPresentable.{w} D] (h : IsQuillenAdjunction adj)
    (I : MorphismProperty C) [IsSmall.{w} I] (hI : cofibrations C = weakSaturation.{w} I)
    (I' J' : MorphismProperty D) [IsSmall.{w} I'] [IsSmall.{w} J']
    (hI' : cofibrations D = weakSaturation.{w} I')
    (hJ' : trivialCofibrations D = weakSaturation.{w} J') :
    IsAccessibleSubcategory.{w} (fun f : Arrow C ↦ h.leftDerivedInverted f.hom) := by
  -- An accessible cofibrant replacement `R`, with trivial fibrations `p X : R X ⟶ X`.
  obtain ⟨d, hd⟩ := exists_smallObjectFactorization I
  let endpoints : I.toSet ⊕ I.toSet → C := Sum.elim (fun a ↦ a.1.left) (fun a ↦ a.1.right)
  obtain ⟨κ, _, hκ⟩ := (ObjectProperty.ofObj endpoints).le_isCardinalPresentable.{w}
  let : (factorizationDiagram d).IsCardinalAccessible κ :=
    hd κ (fun a ↦ hκ _ ⟨Sum.inl a⟩) (fun a ↦ hκ _ ⟨Sum.inr a⟩)
  let R : C ⥤ C := fromPoint ⋙ factorizationDiagram d ⋙ (evaluation _ C).obj 1
  let : (fromPoint (C := C)).IsCardinalAccessible κ := fromPoint_isCardinalAccessible κ
  let : ((evaluation (Fin 3) C).obj 1).IsCardinalAccessible κ := ⟨fun _ _ _ ↦ inferInstance⟩
  let : R.IsCardinalAccessible κ := by dsimp only [R]; infer_instance
  let p (X : C) : R.obj X ⟶ X := d.p.app (fromPoint.obj X)
  have hR (X : C) : IsCofibrant (R.obj X) := by
    have hi : cofibrations C (d.i.app (fromPoint.obj X)) := hI.ge _ (d.hi _)
    let i : ⊥_ C ⟶ R.obj X := d.i.app (fromPoint.obj X)
    exact (isCofibrant_iff_of_isInitial i initialIsInitial).2 ((cofibration_iff _).2 hi)
  have hp (X : C) : WeakEquivalence (p X) := by
    have hq : I.rlp (p X) := d.hp _
    rw [← rlp_weakSaturation.{w}, ← hI, cofibrations_rlp] at hq
    exact ((mem_trivialFibrations_iff _).1 hq).2
  -- The left adjoint `F` preserves all colimits.
  let := adj.leftAdjoint_preservesColimits
  let : F.IsCardinalAccessible κ := ⟨fun _ _ _ ↦ inferInstance⟩
  let : (R ⋙ F).mapArrow.IsCardinalAccessible κ := mapArrow_isCardinalAccessible _ κ
  let := isLocallyPresentable_arrow.{w} C
  let := isLocallyPresentable_arrow.{w} D
  obtain ⟨τ, _, -, -, hτ⟩ := smith_accessible_arrowClasses I' J' hI' hJ'
  have hEq : (fun f : Arrow C ↦ h.leftDerivedInverted f.hom) = ObjectProperty.inverseImage
      (fun f : Arrow D ↦ weakEquivalences D f.hom) (R ⋙ F).mapArrow := by
    funext f
    apply propext
    have e : R.map f.hom ≫ p f.right = p f.left ≫ f.hom :=
      d.p.naturality (fromPoint.map f.hom)
    exact (h.leftDerivedInverted_iff_of_replacement _ _ e).symm.trans
      ((h.leftDerivedInverted_iff_of_cofibrant _).trans (weakEquivalence_iff _))
  rw [hEq]
  exact IsAccessibleSubcategory.inverseImage ⟨τ, inferInstance, hτ⟩ (R ⋙ F).mapArrow κ

end Accessibility

/-! ### The localized model structure -/

section Localization

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [original : ModelCategory C] [target : ModelCategory D]
  [EnrichedOrdinaryCategory SSet.{s} C] [EnrichedOrdinaryCategory SSet.{s} D]
  {F : C ⥤ D} {G : EnrichedFunctor SSet.{s} D C} {adj : F ⊣ enrichedUnderlying G}

/-- **HTT Corollary A.3.7.10.** Let `F ⊣ G` be a simplicial Quillen adjunction between
combinatorial simplicial model categories `C` and `D`, with `C` left proper. There is a model
structure `M` on `C` with the original cofibrations, whose weak equivalences are the maps which
the total left derived functor of `F` carries to isomorphisms in the homotopy category of `D`, and
whose fibrations are the maps with the right lifting property against the maps in both classes.

1. `M` is combinatorial, left proper, and simplicial for the original enrichment, tensors and
  cotensors.
2. `F ⊣ G` is a Quillen adjunction from `M` to `D`. It is still simplicial, since the enrichment
  and the adjunction are unchanged.
3. If the right derived functor of `G` for the original model structures is fully faithful, then
  the Quillen adjunction from `M` to `D` is a Quillen equivalence.

The source also assumes that `D` is left proper and that the trivial cofibrations of `C` have a
small generating set. The proof does not need this. -/
theorem exists_quillenAdjunctionLocalization
    [IsLocallyPresentable.{w} C] [IsLocallyPresentable.{w} D]
    (TC : SimplicialTensorCotensor (C := C)) (TD : SimplicialTensorCotensor (C := D))
    (hC : TC.IsModelCompatible) (hD : TD.IsModelCompatible) (hL : IsLeftProper C)
    (I : MorphismProperty C) [IsSmall.{w} I] (hI : cofibrations C = weakSaturation.{w} I)
    (I' J' : MorphismProperty D) [IsSmall.{w} I'] [IsSmall.{w} J']
    (hI' : cofibrations D = weakSaturation.{w} I')
    (hJ' : trivialCofibrations D = weakSaturation.{w} J')
    (h : IsQuillenAdjunction adj)
    (hAdj : ∀ (X : C) (Z : D), IsIso (enrichedAdjunctionHom adj X Z)) :
    ∃ M : ModelCategory C,
      (∀ ⦃X Y : C⦄ (f : X ⟶ Y), modelCofibrations M f ↔ modelCofibrations original f) ∧
      (∀ ⦃X Y : C⦄ (f : X ⟶ Y), modelWeakEquivalences M f ↔
        letI := original
        IsIso (h.leftDerived.map (Q[C].map f))) ∧
      (∀ ⦃X Y : C⦄ (f : X ⟶ Y), M.categoryWithFibrations.fibrations f ↔
        (modelCofibrations M ⊓ modelWeakEquivalences M).rlp f) ∧
      (∃ (K : MorphismProperty C) (_ : IsSmall.{w} K),
        modelCofibrations M = weakSaturation.{w} K) ∧
      (∃ (K : MorphismProperty C) (_ : IsSmall.{w} K),
        modelCofibrations M ⊓ modelWeakEquivalences M = weakSaturation.{w} K) ∧
      (letI := M; TC.IsModelCompatible) ∧
      (letI := M; IsLeftProper C) ∧
      ∃ q : @IsQuillenAdjunction C D _ _ M target F (enrichedUnderlying G) adj,
        (letI := original; h.rightDerived.Full ∧ h.rightDerived.Faithful) →
          (@IsQuillenAdjunction.leftDerived C D _ _ M target F _ adj q).IsEquivalence := by
  have hS := h.bousfieldWeakEquivalences_leftDerivedInverted TC TD hC hD hAdj hL
  have hA := h.isAccessibleSubcategory_leftDerivedInverted I hI I' J' hI' hJ'
  obtain ⟨M, hc, hw, hI₁, hJ₁, hT, hLM, -⟩ :=
    exists_bousfieldLocalization_of_accessible TC hC hL I hI h.leftDerivedInverted (by rwa [hS])
  have hf : M.categoryWithFibrations.fibrations =
      (modelCofibrations M ⊓ modelWeakEquivalences M).rlp :=
    (letI := M; trivialCofibrations_rlp C).symm
  let : ModelCategory C := original
  rw [hS] at hw
  let loc : LeftBousfieldLocalization C :=
    ⟨M, hc, hw ▸ h.weakEquivalences_le_leftDerivedInverted⟩
  let q := h.of_le_leftDerivedInverted loc hL hw.le
  refine ⟨M, fun _ _ f ↦ by rw [hc], fun _ _ f ↦ by rw [hw]; rfl, fun _ _ f ↦ by rw [hf], hI₁,
    hJ₁, hT, hLM, q, fun ⟨_, _⟩ ↦
      h.isEquivalence_leftDerived_of_eq_leftDerivedInverted loc hw q⟩

end Localization

end

end HigherToposTheory
