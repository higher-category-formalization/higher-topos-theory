module

public import HigherToposTheory.Chapter7.RelativeSingularToposCorollary
public import HigherToposTheory.Chapter4.OriginalOrdinaryStrictModelComparison
public import HigherToposTheory.Chapter4.NativeKanEnrichedPresheafModels
public import HigherToposTheory.Chapter4.MixedNerveInvariance
import all HigherToposTheory.Chapter7.RelativeSingularToposEquivalence
import all HigherToposTheory.Chapter4.OriginalOrdinaryStrictModelComparison
import all HigherToposTheory.Chapter4.StrictEnrichedDiagramModel
import all HigherToposTheory.Chapter4.StrictEnrichedDiagramRestriction
import all HigherToposTheory.Chapter4.NativeKanEnrichedPresheafModels
import all HigherToposTheory.Chapter1.StrictSimplicialDiagrams
import all HigherToposTheory.Chapter4.DiscreteIndexEnrichedDiagrams
import all HigherToposTheory.Chapter6.SpacesDescent.KanSelfEnrichment
import HigherToposTheory.Chapter1.KanJoyalLocalization
import HigherToposTheory.Chapter7.RelativeSingularSheafificationMapping

/-!
# Rectification of simplicial presheaves on a preorder, and HTT Corollary 7.1.4.4

[HTT Corollary 7.1.4.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=721), printed p. 703.

Let `P` be a preorder. The comparison
`strictPresheafNerveComparison P : N((Pᵒᵖ ⥤ SSet)°_proj) ⟶ Fun(L(N(Pᵒᵖ)), spaces)` sends a
bifibrant simplicial presheaf to the functor of `∞`-categories that it presents.

* `PresheafRectification.isCategoricalEquivalence_strictPresheafNerveComparison`: this comparison is
  an equivalence of `∞`-categories, for every preorder `P`. It is the whole-ambient case of
  [HTT Proposition 4.2.4.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=276) for the
  ordinary index `Pᵒᵖ` and simplicial sets. The general proposition is refuted for a proper chunk
  (Hub #3400), but this case is not affected.
* `PresheafRectification.isFullyFaithful_strictPresheafNerveComparison`: in particular it is fully
  faithful.

The proof factors the comparison as three maps. The first extends a bifibrant presheaf to a
diagram on the discrete simplicial category of `Pᵒᵖ`; it is an equivalence because the mapping
complexes agree. The second is the restriction along the coherent realization of `N(Pᵒᵖ)`, an
equivalence by `projectiveBifibrantRestriction_isCategoricalEquivalence_of_ambient`. The third is
an isomorphism of nerves between the bifibrant simplicial sets with their closed self-enrichment and
`spaces`.

With HTT Lemma 7.1.4.2 (`RelativeSingularSheafification.relativeSheafUnitWeakEquivalence`), this
removes both hypotheses of the constructions for HTT Corollary 7.1.4.4 in
`HigherToposTheory.Chapter7.RelativeSingularToposCorollary`. For a paracompact Hausdorff space `X`:

* `isCategoricalEquivalence_singSheafFunctor_of_paracompact`: `Sing_X` induces an equivalence of
  `∞`-categories `N(Top°_{/X}) ⟶ Shv(X)`.
* `isInfinityTopos_spacesOverBaseBifibrantNerve_of_paracompact`: `N(Top°_{/X})` is an `∞`-topos.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits
  MonoidalCategory MorphismProperty Opposite SSet
open HigherToposTheory.StrictSimplicialDiagrams
open HigherToposTheory.SplitUniverseQuillen HigherToposTheory.SpacesOverBaseModel
open scoped Simplicial

universe u

namespace HigherToposTheory.PresheafRectification

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

variable (P : Type u) [Preorder P]

section Glue

variable {X Y Z : SSet.{u}} {n : SimplexCategoryᵒᵖ}

private theorem uncurry_comp_simplex (f : X ⊗ stdSimplex.obj n.unop ⟶ Y)
    (g : Y ⊗ stdSimplex.obj n.unop ⟶ Z) :
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
      ((MonoidalClosed.comp X Y Z).app n (ihomSimplex f, ihomSimplex g))) =
      CartesianMonoidalCategory.lift f
        (CartesianMonoidalCategory.snd X (stdSimplex.obj n.unop)) ≫ g := by
  rcases n with ⟨n⟩
  let φ : (ihom X).obj Y ⊗ (ihom Y).obj Z ⟶ (ihom X).obj Z := MonoidalClosed.comp X Y Z
  let p : ((ihom X).obj Y ⊗ (ihom Y).obj Z).obj (op n) := (ihomSimplex f, ihomSimplex g)
  have hpair : SSet.yonedaEquiv.symm p =
      CartesianMonoidalCategory.lift (MonoidalClosed.curry f) (MonoidalClosed.curry g) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, CartesianMonoidalCategory.lift_fst]
      rfl
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, CartesianMonoidalCategory.lift_snd]
      rfl
  have h1 : SSet.yonedaEquiv.symm (φ.app (op n) p) = SSet.yonedaEquiv.symm p ≫ φ :=
    yonedaEquiv_symm_app φ p
  change MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (φ.app (op n) p)) = _
  rw [h1, hpair, MonoidalClosed.uncurry_natural_left]
  ext d ⟨x, t⟩
  have hf := congrFun (congrArg (fun ψ : X ⊗ stdSimplex.obj n ⟶ Y ↦ (ψ.app d : _ → _))
    (MonoidalClosed.uncurry_curry f)) (x, t)
  have hg := congrFun (congrArg (fun ψ : Y ⊗ stdSimplex.obj n ⟶ Z ↦ (ψ.app d : _ → _))
    (MonoidalClosed.uncurry_curry g))
      (((MonoidalClosed.uncurry (MonoidalClosed.curry f)).app d) (x, t), t)
  change ((ihom.ev Y).app Z).app d
      (((ihom.ev X).app Y).app d (x, (MonoidalClosed.curry f).app d t),
        (MonoidalClosed.curry g).app d t) =
    g.app d (f.app d (x, t), t)
  exact (congrArg (fun u ↦ ((ihom.ev Y).app Z).app d (u, (MonoidalClosed.curry g).app d t))
    hf).trans (by rw [hf] at hg; exact hg)

end Glue

section Native

local instance (priority := 2000) nativeOrdinaryEnrichment :
    EnrichedOrdinaryCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

local instance (priority := 2000) nativeEnrichment :
    EnrichedCategory SSet.{u} SSet.{u} := MonoidalClosed.enrichedCategorySelf SSet.{u}

local instance nativeModel : ModelCategory SSet.{u} := kanQuillenModelCategory

local instance nativePresentable : IsLocallyPresentable.{u} SSet.{u} := by
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  exact ⟨Cardinal.aleph0, inferInstance, inferInstance⟩

local instance nativeBoundariesSmall : IsSmall.{u} modelCategoryQuillen.I.{u} := isSmall_ofHoms _

/-- The discrete simplicial enrichment of `Pᵒᵖ`. -/
abbrev Idx : SmallSimplicialCategory.{u} := discreteSimplicialCategory (Cat.of Pᵒᵖ)

/-- The projective model on native enriched diagrams `Pᵒᵖ → SSet`. -/
def diagramModel : ProjectiveModel (Idx P) kanEnrichedTensors.{u} :=
  projectiveModel (Idx P) kanEnrichedTensors kanEnrichedCotensors
    kanEnrichedTensors_isModelCompatible _ _ kanBoundary_rlp
    modelCategoryQuillen.fibrations_eq.symm

/-- The model category of native enriched diagrams. -/
@[instance_reducible]
def diagramModelCategory : ModelCategory (EnrichedFunctorCategory SSet.{u} (Idx P) SSet.{u}) :=
  (diagramModel P).model

attribute [local instance] diagramModelCategory

/-- The full subcategory of projectively bifibrant native diagrams. -/
abbrev NativeDiagrams : Type (u + 1) :=
  (bifibrantDiagrams (Idx P) (⊤ : ObjectProperty SSet.{u})).FullSubcategory

/-- The restriction of HTT Proposition 4.2.4.4 along `C[N(Pᵒᵖ)] → Pᵒᵖ`. -/
def restriction :
    enrichedNerve (NativeDiagrams P) ⟶
      functorSimplicialSet ((SSet.uliftFunctor.{u + 1, u}).obj (nerve Pᵒᵖ))
        (enrichedNerve (StrictSimplicialDiagrams.bifibrantObjects
          (⊤ : ObjectProperty SSet.{u})).FullSubcategory) :=
  projectiveBifibrantRestriction (Idx P) kanEnrichedTensors kanEnrichedCotensors
    (diagramModel P) ⊤ (coherentRealizationOrdinaryAugmentation Pᵒᵖ)

/-- The restriction along `C[N(Pᵒᵖ)] → Pᵒᵖ` of native bifibrant diagrams is an equivalence of
`∞`-categories (the whole-ambient case of HTT Proposition 4.2.4.4). -/
theorem isCategoricalEquivalence_restriction :
    SimplicialMap.IsCategoricalEquivalence (restriction P) := by
  obtain ⟨N, _, hNC, hNW, _⟩ := JoyalBergner.exists_bergnerModelCategory_quillenEquivalence.{u}
  let := N
  exact projectiveBifibrantRestriction_isCategoricalEquivalence_of_ambient (Idx P)
    kanEnrichedTensors kanEnrichedCotensors kanEnrichedTensors_isModelCompatible (diagramModel P)
    _ _ kanBoundary_rlp modelCategoryQuillen.fibrations_eq.symm hNC hNW
    (coherentRealizationOrdinaryAugmentation Pᵒᵖ)
    (OriginalOrdinaryStrictModelComparison.ordinaryAugmentation_bergnerWeakEquivalence Pᵒᵖ)

section SelfGlue

variable {X Y Z : SSet.{u}} {n : SimplexCategoryᵒᵖ}

private theorem eId_simplex_eq (X : SSet.{u}) (n : SimplexCategoryᵒᵖ) :
    (eId SSet.{u} X).app n PUnit.unit =
      ihomSimplex (CartesianMonoidalCategory.fst X (stdSimplex.obj n.unop)) := by
  apply (ihomSimplex_eq_iff _ _).2
  rw [uncurry_yoneda_ihomSimplex]
  rcases n with ⟨n⟩
  let φ : 𝟙_ SSet.{u} ⟶ (ihom X).obj X := eId SSet.{u} X
  have h1 : SSet.yonedaEquiv.symm (φ.app (op n) PUnit.unit) =
      SSet.yonedaEquiv.symm (PUnit.unit : (𝟙_ SSet.{u}).obj (op n)) ≫ φ :=
    yonedaEquiv_symm_app φ PUnit.unit
  change MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (φ.app (op n) PUnit.unit)) = _
  rw [h1, MonoidalClosed.uncurry_natural_left]
  ext d ⟨x, t⟩
  rfl

private theorem eHomEquiv_simplex_eq (h : X ⟶ Y) (n : SimplexCategoryᵒᵖ) :
    (eHomEquiv SSet.{u} h).app n PUnit.unit =
      ihomSimplex (CartesianMonoidalCategory.fst X (stdSimplex.obj n.unop) ≫ h) := by
  apply (ihomSimplex_eq_iff _ _).2
  rw [uncurry_yoneda_ihomSimplex]
  rcases n with ⟨n⟩
  let φ : 𝟙_ SSet.{u} ⟶ (ihom X).obj Y := eHomEquiv SSet.{u} h
  have h1 : SSet.yonedaEquiv.symm (φ.app (op n) PUnit.unit) =
      SSet.yonedaEquiv.symm (PUnit.unit : (𝟙_ SSet.{u}).obj (op n)) ≫ φ :=
    yonedaEquiv_symm_app φ PUnit.unit
  change MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (φ.app (op n) PUnit.unit)) = _
  rw [h1, MonoidalClosed.uncurry_natural_left]
  ext d ⟨x, t⟩
  rfl

private theorem eComp_ihomSimplex (f : X ⊗ stdSimplex.obj n.unop ⟶ Y)
    (g : Y ⊗ stdSimplex.obj n.unop ⟶ Z) :
    (eComp SSet.{u} X Y Z).app n (ihomSimplex f, ihomSimplex g) =
      ihomSimplex (CartesianMonoidalCategory.lift f
        (CartesianMonoidalCategory.snd X (stdSimplex.obj n.unop)) ≫ g) := by
  apply (ihomSimplex_eq_iff _ _).2
  rw [uncurry_yoneda_ihomSimplex]
  exact uncurry_comp_simplex f g

end SelfGlue

variable {P} in
/-- The ordinary `n`-simplices of the presheaf mapping space as hom simplices between the
native enriched diagrams. -/
private def toHomSimplex (F G : Pᵒᵖ ⥤ SSet.{u}) :
    simplicialPresheafMappingSpace F G ⟶
      hom (DiscreteIndex.enrich (I := Pᵒᵖ) (A := SSet.{u}) F) (DiscreteIndex.enrich G) where
  app n := ↾fun α ↦
    { app := fun V ↦ ihomSimplex (α.app V)
      naturality := fun {m} θ {V W} f ↦ by
        have hF := congrArg (fun φ : 𝟙_ SSet.{u} ⟶ _ ↦ φ.app m PUnit.unit)
          (DiscreteIndex.point_enrich (I := Pᵒᵖ) (A := SSet.{u}) F (x := V) (y := W) f)
        have hG := congrArg (fun φ : 𝟙_ SSet.{u} ⟶ _ ↦ φ.app m PUnit.unit)
          (DiscreteIndex.point_enrich (I := Pᵒᵖ) (A := SSet.{u}) G (x := V) (y := W) f)
        change ((DiscreteIndex.enrich F).map V W).app m f = _ at hF
        change ((DiscreteIndex.enrich G).map V W).app m f = _ at hG
        rw [hF, hG]
        erw [ihomSimplex_naturality, ihomSimplex_naturality]
        erw [eHomEquiv_simplex_eq, eHomEquiv_simplex_eq, eComp_ihomSimplex, eComp_ihomSimplex]
        congr 1
        have hα := α.naturality f
        ext d ⟨a, t⟩
        let x : ((presheafTensor F (stdSimplex.obj n.unop)).obj V).obj d :=
          (a, (stdSimplex.map θ.unop).app d t)
        have h := NatTrans.congr_app hα d
        exact congrArg (fun g : ((presheafTensor F (stdSimplex.obj n.unop)).obj V).obj d ⟶
          (G.obj W).obj d ↦ g x) h }
  naturality n m θ := by
    apply ConcreteCategory.hom_ext
    intro α
    apply HomSimplex.ext
    funext V
    exact ihomSimplex_naturality θ (α.app V)

private theorem ihomSimplex_uncurry {X Y : SSet.{u}} {n : SimplexCategoryᵒᵖ}
    (x : ((ihom X).obj Y).obj n) :
    ihomSimplex (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm x)) = x := by
  unfold ihomSimplex
  rw [MonoidalClosed.curry_uncurry, Equiv.apply_symm_apply]

private theorem ihomSimplex_injective {X Y : SSet.{u}} {n : SimplexCategoryᵒᵖ}
    {f g : X ⊗ stdSimplex.obj n.unop ⟶ Y} (h : ihomSimplex f = ihomSimplex g) : f = g := by
  rw [← uncurry_yoneda_ihomSimplex f, ← uncurry_yoneda_ihomSimplex g, h]

variable {P} in
private theorem toHomSimplex_bijective (F G : Pᵒᵖ ⥤ SSet.{u}) (n : SimplexCategoryᵒᵖ) :
    Function.Bijective ((toHomSimplex F G).app n) := by
  constructor
  · intro α β h
    apply NatTrans.ext
    funext V
    apply ihomSimplex_injective
    exact congrArg (fun η : HomSimplex (DiscreteIndex.enrich (I := Pᵒᵖ) (A := SSet.{u}) F)
      (DiscreteIndex.enrich G) n ↦ η.app V) h
  · intro η
    refine ⟨{ app := fun V ↦ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (η.app V))
              naturality := fun V W f ↦ ?_ }, ?_⟩
    · let V' : (Idx P : Type u) := V
      let W' : (Idx P : Type u) := W
      let f' : (V' ⟶[SSet.{u}] W').obj n := f
      have hη := η.naturality (𝟙 n) f'
      have hF := congrArg (fun φ : 𝟙_ SSet.{u} ⟶ _ ↦ φ.app n PUnit.unit)
        (DiscreteIndex.point_enrich (I := Pᵒᵖ) (A := SSet.{u}) F (x := V) (y := W) f)
      have hG := congrArg (fun φ : 𝟙_ SSet.{u} ⟶ _ ↦ φ.app n PUnit.unit)
        (DiscreteIndex.point_enrich (I := Pᵒᵖ) (A := SSet.{u}) G (x := V) (y := W) f)
      change ((DiscreteIndex.enrich F).map V W).app n f = _ at hF
      change ((DiscreteIndex.enrich G).map V W).app n f = _ at hG
      simp only [Functor.map_id_apply] at hη
      rw [hF, hG, ← ihomSimplex_uncurry (η.app V), ← ihomSimplex_uncurry (η.app W)] at hη
      erw [eHomEquiv_simplex_eq, eHomEquiv_simplex_eq, eComp_ihomSimplex, eComp_ihomSimplex] at hη
      have h := ihomSimplex_injective hη
      ext d ⟨a, t⟩
      exact congrArg (fun g : (F.obj V ⊗ stdSimplex.obj n.unop) ⟶ G.obj W ↦ g.app d (a, t)) h
    · apply HomSimplex.ext
      funext V
      exact ihomSimplex_uncurry (η.app V)

variable {P} in
private instance toHomSimplex_isIso (F G : Pᵒᵖ ⥤ SSet.{u}) : IsIso (toHomSimplex F G) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  exact (isIso_iff_bijective _).2 (toHomSimplex_bijective F G n)

private theorem diagram_cofibrations_eq :
    cofibrations (EnrichedFunctorCategory SSet.{u} (Idx P) SSet.{u}) =
      EnrichedFunctorCategory.projectiveCofibrations := by
  rw [← trivialFibrations_llp]
  change (fibrations _ ⊓ weakEquivalences _).llp = _
  rw [(diagramModel P).fibrations_eq, (diagramModel P).weakEquivalences_eq,
    EnrichedFunctorCategory.projectiveCofibrations]

variable {P} in
private theorem isCofibrant_iff_restrict (G : EnrichedFunctorCategory SSet.{u} (Idx P) SSet.{u}) :
    IsCofibrant G ↔ letI := projectiveKanQuillenModelCategory Pᵒᵖ
      IsCofibrant (DiscreteIndex.restrictDiagrams.obj G) := by
  let := projectiveKanQuillenModelCategory Pᵒᵖ
  let R := DiscreteIndex.restrictDiagrams (I := Pᵒᵖ) (A := SSet.{u})
  rw [isCofibrant_iff, cofibration_iff, diagram_cofibrations_eq,
    DiscreteIndex.projectiveCofibrations_iff_restrict,
    isCofibrant_iff_of_isInitial (R.map (initial.to G))
      (IsInitial.isInitialObj R _ initialIsInitial),
    cofibration_iff, projectiveKanQuillenModelCategory_cofibrations]

variable {P} in
private theorem isFibrant_iff_restrict (G : EnrichedFunctorCategory SSet.{u} (Idx P) SSet.{u}) :
    IsFibrant G ↔ letI := projectiveKanQuillenModelCategory Pᵒᵖ
      IsFibrant (DiscreteIndex.restrictDiagrams.obj G) := by
  let := projectiveKanQuillenModelCategory Pᵒᵖ
  let R := DiscreteIndex.restrictDiagrams (I := Pᵒᵖ) (A := SSet.{u})
  rw [isFibrant_iff, fibration_iff, (diagramModel P).fibrations_eq,
    isFibrant_iff_of_isTerminal (R.map (terminal.from G))
      (IsTerminal.isTerminalObj R _ terminalIsTerminal),
    fibration_iff, projectiveKanQuillenModelCategory_fibrations]
  rfl

variable {P} in
private theorem enrich_bifibrant (F : Pᵒᵖ ⥤ SSet.{u})
    (hF : letI := simplicialPresheafEnrichedOrdinaryCategory P
      letI := projectiveKanQuillenModelCategory Pᵒᵖ
      letI := forgetEnrichmentModelCategory (Pᵒᵖ ⥤ SSet.{u})
      Bifibrant (Pᵒᵖ ⥤ SSet.{u}) F) :
    bifibrantDiagrams (Idx P) (⊤ : ObjectProperty SSet.{u})
      (EnrichedFunctorCategory.of (DiscreteIndex.enrich F)) := by
  let := simplicialPresheafEnrichedOrdinaryCategory P
  let := projectiveKanQuillenModelCategory Pᵒᵖ
  have hc : IsCofibrant F := (isCofibrant_forgetEnrichment_iff _ F).1 hF.1
  have hf : IsFibrant F := (isFibrant_forgetEnrichment_iff _ F).1 hF.2
  refine ⟨fun _ ↦ trivial, ?_, ?_⟩
  · rw [isCofibrant_iff_restrict]
    change IsCofibrant (DiscreteIndex.forget (DiscreteIndex.enrich F))
    rw [DiscreteIndex.forget_enrich]
    exact hc
  · rw [isFibrant_iff_restrict]
    change IsFibrant (DiscreteIndex.forget (DiscreteIndex.enrich F))
    rw [DiscreteIndex.forget_enrich]
    exact hf

/-- Extension of bifibrant simplicial presheaves to the discrete simplicial index. -/
private def enrichFunctor :
    letI := simplicialPresheafEnrichedOrdinaryCategory P
    letI := projectiveKanQuillenModelCategory Pᵒᵖ
    letI := forgetEnrichmentModelCategory (Pᵒᵖ ⥤ SSet.{u})
    EnrichedFunctor SSet.{u} (BifibrantCategory (Pᵒᵖ ⥤ SSet.{u})) (NativeDiagrams P) :=
  letI := simplicialPresheafEnrichedOrdinaryCategory P
  letI := projectiveKanQuillenModelCategory Pᵒᵖ
  letI := forgetEnrichmentModelCategory (Pᵒᵖ ⥤ SSet.{u})
  { obj := fun F ↦ ⟨EnrichedFunctorCategory.of (DiscreteIndex.enrich F.val),
      enrich_bifibrant F.val F.property⟩
    map := fun F G ↦ toHomSimplex F.val G.val ≫
      (diagramHomIso (EnrichedFunctorCategory.of (DiscreteIndex.enrich F.val))
        (EnrichedFunctorCategory.of (DiscreteIndex.enrich G.val))).inv
    map_id := fun F ↦ by
      rw [← cancel_mono (diagramHomIso (EnrichedFunctorCategory.of (DiscreteIndex.enrich F.val))
        (EnrichedFunctorCategory.of (DiscreteIndex.enrich F.val))).hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      refine (?_ : _ = homId _).trans (diagramId_diagramHomIso _).symm
      apply StrictSimplicialDiagrams.hom_ext
      intro V
      rw [homId_app]
      ext n ⟨⟩
      exact (eId_simplex_eq _ n).symm
    map_comp := fun F G H ↦ by
      rw [← cancel_mono (diagramHomIso (EnrichedFunctorCategory.of (DiscreteIndex.enrich F.val))
        (EnrichedFunctorCategory.of (DiscreteIndex.enrich H.val))).hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      erw [diagramComp_diagramHomIso]
      rw [tensorHom_comp_tensorHom_assoc, Category.assoc, Iso.inv_hom_id, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, Category.comp_id]
      apply StrictSimplicialDiagrams.hom_ext
      intro V
      rw [Category.assoc, Category.assoc, homComp_app, tensorHom_comp_tensorHom_assoc]
      ext n ⟨α, β⟩
      exact (eComp_ihomSimplex (α.app V) (β.app V)).symm }

private theorem kanComplex_of_iso' {A B : SSet.{u}} [A.KanComplex] (e : A ≅ B) : B.KanComplex := by
  apply (kanComplex_iff_hornFilling B).2
  intro n i f
  obtain ⟨l, hl⟩ := (kanComplex_iff_hornFilling A).1 inferInstance n i (f ≫ e.inv)
  exact ⟨l ≫ e.hom, by rw [← Category.assoc, hl, Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩

/-- The enrichment of the native bifibrant diagrams, recorded for later sections. -/
@[reducible] def nativeDiagramsEnriched : EnrichedCategory SSet.{u} (NativeDiagrams P) :=
  (instEnrichedOrdinaryCategoryFullSubcategory SSet.{u}
    (bifibrantDiagrams (Idx P) (⊤ : ObjectProperty SSet.{u}))).toEnrichedCategory

private instance nativeDiagrams_kan' (F G : NativeDiagrams P) :
    (F ⟶[SSet.{u}] G).KanComplex := by
  let := F.property.2.1
  let := G.property.2.2
  exact (EnrichedFunctorCategory.diagramTensors kanEnrichedTensors.{u}).kanComplex_hom
    (EnrichedFunctorCategory.diagramCotensors kanEnrichedCotensors.{u})
    (diagramModel P).compatible F.obj G.obj

private instance nativeDiagrams_kan (F G : ForgetEnrichment SSet.{u} (NativeDiagrams P)) :
    (F ⟶[SSet.{u}] G).KanComplex :=
  nativeDiagrams_kan' P (ForgetEnrichment.to SSet.{u} F) (ForgetEnrichment.to SSet.{u} G)

private theorem enrichFunctor_map_isIso :
    letI := simplicialPresheafEnrichedOrdinaryCategory P
    letI := projectiveKanQuillenModelCategory Pᵒᵖ
    letI := forgetEnrichmentModelCategory (Pᵒᵖ ⥤ SSet.{u})
    ∀ F G : BifibrantCategory (Pᵒᵖ ⥤ SSet.{u}), IsIso ((enrichFunctor P).map F G) := by
  intro F G
  change IsIso (toHomSimplex F.val G.val ≫ _)
  infer_instance

private theorem isCategoricalEquivalence_enrichNerve :
    letI := simplicialPresheafEnrichedOrdinaryCategory P
    letI := projectiveKanQuillenModelCategory Pᵒᵖ
    letI := forgetEnrichmentModelCategory (Pᵒᵖ ⥤ SSet.{u})
    SimplicialMap.IsCategoricalEquivalence
      (originalNerveMap.{u, u + 1} (BifibrantCategory (Pᵒᵖ ⥤ SSet.{u})) (enrichFunctor P)) := by
  let := simplicialPresheafEnrichedOrdinaryCategory P
  let := projectiveKanQuillenModelCategory Pᵒᵖ
  let := forgetEnrichmentModelCategory (Pᵒᵖ ⥤ SSet.{u})
  let Φ : EnrichedFunctor SSet.{u} (ForgetEnrichment SSet.{u} (BifibrantCategory (Pᵒᵖ ⥤ SSet.{u})))
      (ForgetEnrichment SSet.{u} (NativeDiagrams P)) := enrichFunctor P
  have hKan : ∀ F G : ForgetEnrichment SSet.{u} (BifibrantCategory (Pᵒᵖ ⥤ SSet.{u})),
      (F ⟶[SSet.{u}] G).KanComplex := fun F G ↦ by
    have := enrichFunctor_map_isIso P (ForgetEnrichment.to SSet.{u} F)
      (ForgetEnrichment.to SSet.{u} G)
    exact kanComplex_of_iso' (asIso ((enrichFunctor P).map (ForgetEnrichment.to SSet.{u} F)
      (ForgetEnrichment.to SSet.{u} G))).symm
  have h := (SimplicialFunctor.isGeometricEquivalence_iff_simplicialNerve Φ).1 ?_
  · exact h
  rw [SimplicialFunctor.IsGeometricEquivalence, SimplicialFunctor.isGeometricEquivalence_iff]
  refine ⟨fun F G ↦ ?_, ⟨fun y ↦ ?_⟩⟩
  · have := enrichFunctor_map_isIso P (ForgetEnrichment.to SSet.{u} F)
      (ForgetEnrichment.to SSet.{u} G)
    exact Functor.map_isIso _ ((enrichFunctor P).map (ForgetEnrichment.to SSet.{u} F)
      (ForgetEnrichment.to SSet.{u} G))
  · let G : NativeDiagrams P := ForgetEnrichment.to SSet.{u} (show ForgetEnrichment SSet.{u}
      (NativeDiagrams P) from y)
    have hbif : Bifibrant (Pᵒᵖ ⥤ SSet.{u})
        (DiscreteIndex.forget (I := Pᵒᵖ) (A := SSet.{u}) G.obj.toEnrichedFunctor) :=
      ⟨(isCofibrant_forgetEnrichment_iff _ _).2 ((isCofibrant_iff_restrict G.obj).1 G.property.2.1),
        (isFibrant_forgetEnrichment_iff _ _).2 ((isFibrant_iff_restrict G.obj).1 G.property.2.2)⟩
    let x : ForgetEnrichment SSet.{u} (BifibrantCategory (Pᵒᵖ ⥤ SSet.{u})) :=
      ForgetEnrichment.of SSet.{u} ⟨_, hbif⟩
    refine ⟨LeanFormalizations.Quasicategories.SimplicialComponents.of x, ⟨eqToIso ?_⟩⟩
    change LeanFormalizations.Quasicategories.SimplicialComponents.of (Φ.obj x) = y
    have hG : (Φ.obj x : NativeDiagrams P) = G := by
      apply ObjectProperty.FullSubcategory.ext
      exact DiscreteIndex.enrich_forget G.obj.toEnrichedFunctor
    exact congrArg (fun z : NativeDiagrams P ↦
      LeanFormalizations.Quasicategories.SimplicialComponents.of
        (C := ForgetEnrichment SSet.{u} (NativeDiagrams P)) (ForgetEnrichment.of SSet.{u} z)) hG

/-- The bifibrant simplicial sets, with the native (closed) self-enrichment. -/
abbrev BifSSet : Type (u + 1) :=
  (StrictSimplicialDiagrams.bifibrantObjects (⊤ : ObjectProperty SSet.{u})).FullSubcategory

/-- The enrichment of `BifSSet` used by the restriction, recorded for later sections. -/
@[reducible] def bifSSetEnriched : EnrichedCategory SSet.{u} BifSSet.{u} :=
  (instEnrichedOrdinaryCategoryFullSubcategory SSet.{u}
    (StrictSimplicialDiagrams.bifibrantObjects (⊤ : ObjectProperty SSet.{u}))).toEnrichedCategory

variable {P} in
private theorem evaluate_enrichFunctor_simplex (F G : Pᵒᵖ ⥤ SSet.{u}) {d : SimplexCategoryᵒᵖ}
    (α : (simplicialPresheafMappingSpace F G).obj d) {X Y : Idx P}
    (f : (show Pᵒᵖ from X) ⟶ (show Pᵒᵖ from Y)) :
    (eComp SSet.{u} (F.obj X) (G.obj X) (G.obj Y)).app d
      (((diagramHomIso (EnrichedFunctorCategory.of (DiscreteIndex.enrich (I := Pᵒᵖ) F))
          (EnrichedFunctorCategory.of (DiscreteIndex.enrich (I := Pᵒᵖ) G))).hom.app d
        (((toHomSimplex F G) ≫
          (diagramHomIso (EnrichedFunctorCategory.of (DiscreteIndex.enrich (I := Pᵒᵖ) F))
            (EnrichedFunctorCategory.of (DiscreteIndex.enrich (I := Pᵒᵖ) G))).inv).app d α)).app X,
        ((DiscreteIndex.enrich (I := Pᵒᵖ) (A := SSet.{u}) G).map X Y).app d
          ((DiscreteIndex.point (I := Pᵒᵖ) (x := X) (y := Y) f).app d PUnit.unit)) =
      ihomSimplex (α.app X ≫ G.map f) := by
  have h1 : (diagramHomIso (EnrichedFunctorCategory.of (DiscreteIndex.enrich (I := Pᵒᵖ) F))
          (EnrichedFunctorCategory.of (DiscreteIndex.enrich (I := Pᵒᵖ) G))).hom.app d
        (((toHomSimplex F G) ≫
          (diagramHomIso (EnrichedFunctorCategory.of (DiscreteIndex.enrich (I := Pᵒᵖ) F))
            (EnrichedFunctorCategory.of (DiscreteIndex.enrich (I := Pᵒᵖ) G))).inv).app d α) =
      (toHomSimplex F G).app d α := by
    rw [← NatTrans.comp_app_apply, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  have h2 : ((DiscreteIndex.enrich (I := Pᵒᵖ) (A := SSet.{u}) G).map X Y).app d
      ((DiscreteIndex.point (I := Pᵒᵖ) (x := X) (y := Y) f).app d PUnit.unit) =
      (eHomEquiv SSet.{u} (G.map f)).app d PUnit.unit := by
    rw [← DiscreteIndex.point_enrich]
    rfl
  rw [h1, h2]
  erw [eHomEquiv_simplex_eq, eComp_ihomSimplex]
  congr 1

end Native

section Target

local instance (priority := 3000) bifSSetInst : EnrichedCategory SSet.{u} BifSSet.{u} :=
  bifSSetEnriched

private theorem native_id_eq (X : SSet.{u}) :
    MonoidalClosed.id X =
      @eId SSet.{u} _ _ SSet.{u}
        SimplicialObject.instSimplicialCategorySSet.toEnrichedCategory X := by
  apply MonoidalClosed.uncurry_injective
  ext n ⟨x, _⟩
  rfl

/-- A bifibrant simplicial set regarded as a Kan complex. -/
private def toKan :
    EnrichedFunctor SSet.{u} (ForgetEnrichment SSet.{u} BifSSet.{u}) KanCat.{u} where
  obj X := ⟨(ForgetEnrichment.to SSet.{u} X).obj,
    (kanQuillen_isFibrant_iff_kanComplex _).1 (ForgetEnrichment.to SSet.{u} X).property.2.2⟩
  map _ _ := 𝟙 _
  map_id X := by
    rw [Category.comp_id]
    exact native_id_eq _
  map_comp X Y Z := by
    rw [Category.comp_id, id_tensorHom_id, Category.id_comp]
    exact (kanSelfEnrichment_comp _ _ _).symm

local instance targetModel : ModelCategory SSet.{u} := kanQuillenModelCategory

private theorem kanQuillen_isCofibrant' (K : SSet.{u}) : IsCofibrant K :=
  (isCofibrant_iff_of_isInitial (initial.to K) initialIsInitial).2
    ((modelCategoryQuillen.cofibration_iff _).2 inferInstance)

private instance bifSSet_kan (X Y : ForgetEnrichment SSet.{u} BifSSet.{u}) :
    (X ⟶[SSet.{u}] Y).KanComplex :=
  inferInstanceAs ((toKan.obj X ⟶[SSet.{u}] toKan.obj Y).KanComplex)

/-- A Kan complex regarded as a bifibrant simplicial set. -/
private def fromKan :
    EnrichedFunctor SSet.{u} KanCat.{u} (ForgetEnrichment SSet.{u} BifSSet.{u}) where
  obj X := ForgetEnrichment.of SSet.{u} ⟨X.obj, trivial, kanQuillen_isCofibrant' _,
    (kanQuillen_isFibrant_iff_kanComplex _).2 X.property⟩
  map _ _ := 𝟙 _
  map_id X := by
    rw [Category.comp_id]
    exact (native_id_eq _).symm
  map_comp X Y Z := by
    rw [Category.comp_id, id_tensorHom_id, Category.id_comp]
    exact kanSelfEnrichment_comp _ _ _

/-- The coherent nerve of the natively enriched bifibrant simplicial sets is `spaces`. -/
private def bifSSetNerveIso :
    SimplicialNerve (ForgetEnrichment SSet.{u} BifSSet.{u}) ≅ spaces.{u} where
  hom := SimplicialNerve.map toKan
  inv := SimplicialNerve.map fromKan
  hom_inv_id := by
    ext n F
    refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun X Y ↦ ?_
    change (F.map X Y ≫ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = F.map X Y
    simp only [Category.comp_id]
  inv_hom_id := by
    ext n F
    refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun X Y ↦ ?_
    change (F.map X Y ≫ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = F.map X Y
    simp only [Category.comp_id]

local instance (priority := 3000) nativeDiagramsInst :
    EnrichedCategory SSet.{u} (NativeDiagrams P) := nativeDiagramsEnriched P

private theorem enrichNerve_comp_restriction :
    letI := simplicialPresheafEnrichedOrdinaryCategory P
    letI := projectiveKanQuillenModelCategory Pᵒᵖ
    letI := forgetEnrichmentModelCategory (Pᵒᵖ ⥤ SSet.{u})
    originalNerveMap.{u, u + 1} (BifibrantCategory (Pᵒᵖ ⥤ SSet.{u})) (enrichFunctor P) ≫
      restriction P ≫ (ihom _).map bifSSetNerveIso.{u}.hom =
      strictPresheafNerveComparison P := by
  let := simplicialPresheafEnrichedOrdinaryCategory P
  let := projectiveKanQuillenModelCategory Pᵒᵖ
  let := forgetEnrichmentModelCategory (Pᵒᵖ ⥤ SSet.{u})
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right]
  unfold restriction projectiveBifibrantRestriction bifibrantRestriction
    strictPresheafNerveComparison BivariateKanData.toFunSpaces
  rw [uncurry_restriction, MonoidalClosed.uncurry_curry, coherentRealizationOrdinaryAugmentation,
    Equiv.apply_symm_apply]
  ext ⟨n⟩ ⟨⟨c⟩, s⟩
  induction n using SimplexCategory.rec with | _ n => ?_
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun i j ↦ ?_
  ext d : 2
  ext p
  let F := ForgetEnrichment.to SSet.{u} (s.obj i)
  let G := ForgetEnrichment.to SSet.{u} (s.obj j)
  have hij : i.as.down ≤ j.as.down := pathDownLE (i := i) (j := j) (p.obj 0)
  let f : c.obj i.as.down ⟶ c.obj j.as.down := c.map (homOfLE hij)
  let α : (simplicialPresheafMappingSpace F.val G.val).obj d := (s.map i j).app d p
  refine (evaluate_enrichFunctor_simplex F.val G.val α (X := c.obj i.as.down)
    (Y := c.obj j.as.down) f).trans ?_
  apply (ihomSimplex_eq_iff _ _).2
  rw [uncurry_yoneda_ihomSimplex]
  change _ = MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
    ((eHomWhiskerLeft SSet.{u} ((projectivePresheafBivariateData P).obj F (c.obj i.as.down))
      ((projectivePresheafBivariateData P).mapC G f)).app d
        (ihomSimplex (α.app (c.obj i.as.down)))))
  rw [uncurry_yoneda_eHomWhiskerLeft_kan]
  rfl

end Target

/-- **The rectification comparison for simplicial presheaves on a preorder is an equivalence.**
For every preorder `P`, the comparison
`Ψ_P : N((Pᵒᵖ ⥤ SSet)^\circ_proj) ⟶ Fun(L(N(Pᵒᵖ)), spaces)` is an equivalence of
`∞`-categories. This is the case of the whole ambient category of simplicial sets in
HTT Proposition 4.2.4.4 for the ordinary index `Pᵒᵖ`. -/
theorem isCategoricalEquivalence_strictPresheafNerveComparison :
    SimplicialMap.IsCategoricalEquivalence (strictPresheafNerveComparison P) := by
  rw [← enrichNerve_comp_restriction P]
  exact (isCategoricalEquivalence_enrichNerve P).comp ((isCategoricalEquivalence_restriction P).comp
    (SimplicialMap.IsCategoricalEquivalence.of_isIso _))

/-- **Full faithfulness of `Ψ_P`** (the hypothesis `hRect` of the constructions for
HTT Corollary 7.1.4.4), for every preorder `P`. -/
theorem isFullyFaithful_strictPresheafNerveComparison :
    SimplicialMap.IsFullyFaithful (strictPresheafNerveComparison P) :=
  ((SimplicialMap.isGeometricEquivalence_iff _).1
    (isCategoricalEquivalence_strictPresheafNerveComparison P)).1

end

end HigherToposTheory.PresheafRectification

namespace HigherToposTheory

variable (X : TopCat.{u}) [T2Space X] [ParacompactSpace X]

/-- **HTT Corollary 7.1.4.4 (basis-sheaf form)**: for a paracompact Hausdorff space `X`, the functor
`singBasisFunctor X : N(Top°_{/X}) ⟶ Shv(B)` to sheaves on the basis `B` of open `F_σ` sets is an
equivalence of `∞`-categories. -/
theorem isCategoricalEquivalence_singBasisFunctor_of_paracompact :
    SimplicialMap.IsCategoricalEquivalence (singBasisFunctor X) :=
  isCategoricalEquivalence_singBasisFunctor X
    (RelativeSingularSheafification.relativeSheafUnitWeakEquivalence X)
    (PresheafRectification.isFullyFaithful_strictPresheafNerveComparison _)

/-- **HTT Corollary 7.1.4.4**: for a paracompact Hausdorff space `X`, the functor `Sing_X` induces
an equivalence of `∞`-categories `N(Top°_{/X}) ⟶ Shv(X)`. -/
theorem isCategoricalEquivalence_singSheafFunctor_of_paracompact :
    SimplicialMap.IsCategoricalEquivalence (singSheafFunctor X) :=
  isCategoricalEquivalence_singSheafFunctor X
    (RelativeSingularSheafification.relativeSheafUnitWeakEquivalence X)
    (PresheafRectification.isFullyFaithful_strictPresheafNerveComparison _)

/-- **HTT Corollary 7.1.4.4 (`∞`-topos)**: for a paracompact Hausdorff space `X`, the
`∞`-category `N(Top°_{/X})` is an `∞`-topos. -/
theorem isInfinityTopos_spacesOverBaseBifibrantNerve_of_paracompact :
    IsInfinityTopos.{u, u + 1} (spacesOverBaseBifibrantNerve X (paracompactOpens X)) :=
  isInfinityTopos_spacesOverBaseBifibrantNerve X
    (RelativeSingularSheafification.relativeSheafUnitWeakEquivalence X)
    (PresheafRectification.isFullyFaithful_strictPresheafNerveComparison _)

end HigherToposTheory
