module

public import HigherToposTheory.Chapter4.StrictEnrichedDiagramComparison
public import HigherToposTheory.Chapter4.EnrichedChunkHomotopyClasses
import all HigherToposTheory.Chapter4.StrictEnrichedDiagramComparison
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# From derived evaluation to literal enriched restriction

The small-universe reduction in HTT Proposition 4.2.4.4. The map of
simplicial sets uses the given coherent-realization functor through the
original evaluation formula.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty MonoidalCategory MonoidalClosed
open HigherToposTheory.JoyalBergner

universe u

namespace HigherToposTheory.StrictSimplicialDiagrams

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] joyalModelCategory

private abbrev joyalQ := (weakEquivalences SSet.{u}).Q

local notation "J" => joyalQ
local notation "W" => bergnerWeakEquivalences
local notation "L" => MorphismProperty.Q bergnerWeakEquivalences
local notation "R" => coherentRealization
local notation "N" => simplicialNerveFunctor

private theorem joyalFibrant (X : SSet.{u}) [X.Quasicategory] : IsFibrant X := by
  let : (⊤_ SSet.{u}).Quasicategory :=
    (SSet.quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2
      ⟨SSet.innerFibrations.id_mem _⟩
  rw [isFibrant_iff, fibration_iff, joyalModelCategory_classes.{u}.2.2]
  exact (SSet.categoricalFibrations_iff_quasicategoryIsofibrations _).2
    (SSet.quasicategoryIsofibrations_terminal_from X)

private theorem productQuillen (S : SSet.{u}) :
    IsQuillenAdjunction (ihom.adjunction S) := by
  have hc {X Y : SSet.{u}} (f : X ⟶ Y) (hf : cofibrations SSet.{u} f) :
      cofibrations SSet.{u} (S ◁ f) := by
    rw [joyalModelCategory_classes.{u}.1] at hf ⊢
    let : Mono f := hf
    exact inferInstanceAs (Mono ((tensorLeft S).map f))
  refine ⟨fun _ _ f hf ↦ hc f hf, fun X Y f hf ↦ ?_⟩
  refine ⟨hc f hf.1, (joyalModelCategory_weakEquivalences_iff _).2 ?_⟩
  exact ((joyalModelCategory_weakEquivalences_iff _).1 hf.2).whiskerLeft S

private def localizedAdjunct {C D : Type*} [Category* C] [Category* D]
    [ModelCategory C] [ModelCategory D] {F : C ⥤ D} {G : D ⥤ C} {adj : F ⊣ G}
    (q : IsQuillenAdjunction adj) (X : C) (Y : D) [IsCofibrant X] [IsFibrant Y] :
    ((weakEquivalences C).Q.obj X ⟶ (weakEquivalences C).Q.obj (G.obj Y)) ≃
      ((weakEquivalences D).Q.obj (F.obj X) ⟶ (weakEquivalences D).Q.obj Y) :=
  ((Iso.homCongr (asIso (q.leftComparison.app X)).symm (Iso.refl _)).trans
    ((q.derivedAdjunction.homEquiv _ _).trans
      (Iso.homCongr (Iso.refl _) (asIso (q.rightComparison.app Y)).symm))).symm

private theorem localizedAdjunct_map {C D : Type*} [Category* C] [Category* D]
    [ModelCategory C] [ModelCategory D] {F : C ⥤ D} {G : D ⥤ C} {adj : F ⊣ G}
    (q : IsQuillenAdjunction adj) {X : C} {Y : D} [IsCofibrant X] [IsFibrant Y]
    (f : X ⟶ G.obj Y) :
    localizedAdjunct q X Y ((weakEquivalences C).Q.map f) =
      (weakEquivalences D).Q.map ((adj.homEquiv _ _).symm f) := by
  apply (localizedAdjunct q X Y).symm.injective
  simp [localizedAdjunct, q.derived_homEquiv]

section Bergner

variable [ModelCategory SmallSimplicialCategory.{u}]
  (hW : weakEquivalences SmallSimplicialCategory.{u} = W)

private def bergnerHomEquiv (D E : SmallSimplicialCategory.{u}) :
    ((weakEquivalences SmallSimplicialCategory.{u}).Q.obj D ⟶
      (weakEquivalences SmallSimplicialCategory.{u}).Q.obj E) ≃
      ((L).obj D ⟶ (L).obj E) := by
  let I := (weakEquivalences SmallSimplicialCategory.{u}).Q
  let : (L).IsLocalization (weakEquivalences SmallSimplicialCategory.{u}) := by
    rw [hW]
    infer_instance
  let e := Localization.uniq I L (weakEquivalences SmallSimplicialCategory.{u})
  let i := Localization.compUniqFunctor I L (weakEquivalences SmallSimplicialCategory.{u})
  exact e.fullyFaithfulFunctor.homEquiv.trans (Iso.homCongr (i.app D) (i.app E))

private theorem bergnerHomEquiv_map {D E : SmallSimplicialCategory.{u}} (f : D ⟶ E) :
    bergnerHomEquiv hW D E ((weakEquivalences SmallSimplicialCategory.{u}).Q.map f) =
      (L).map f := by
  let I := (weakEquivalences SmallSimplicialCategory.{u}).Q
  let : (L).IsLocalization (weakEquivalences SmallSimplicialCategory.{u}) := by
    rw [hW]
    infer_instance
  let i := Localization.compUniqFunctor I L (weakEquivalences SmallSimplicialCategory.{u})
  change i.inv.app D ≫ (I ⋙ (Localization.uniq I L _).functor).map f ≫ i.hom.app E = _
  exact NatIso.naturality_1 i f

private def coherentAdjunctEquiv
    (hC : cofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} bergnerGenerators)
    (K : SSet.{u}) (E : SmallSimplicialCategory.{u}) [IsFibrant E] :
    ((J).obj K ⟶ (J).obj ((N).obj E)) ≃ ((L).obj ((R).obj K) ⟶ (L).obj E) :=
  letI := joyal_isCofibrant K
  (localizedAdjunct (isQuillenAdjunction_coherentRealization hC hW) K E).trans
    (bergnerHomEquiv hW _ _)

private theorem coherentAdjunctEquiv_map
    (hC : cofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} bergnerGenerators)
    {K : SSet.{u}} {E : SmallSimplicialCategory.{u}} [IsFibrant E] (f : K ⟶ (N).obj E) :
    coherentAdjunctEquiv hW hC K E ((J).map f) =
      (L).map ((coherentRealizationAdjunction.homEquiv K E).symm f) := by
  let := joyal_isCofibrant K
  rw [coherentAdjunctEquiv, Equiv.trans_apply, localizedAdjunct_map, bergnerHomEquiv_map]

end Bergner

section Restriction

variable [ModelCategory SmallSimplicialCategory.{u}]
  (hC : cofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} bergnerGenerators)
  (hW : weakEquivalences SmallSimplicialCategory.{u} = W)
  (C : SmallSimplicialCategory.{u}) {A : Type u} [Category.{u} A]
  [EnrichedOrdinaryCategory SSet.{u} A]
  (P : ObjectProperty (EnrichedFunctorCategory SSet.{u} C A)) (Q : ObjectProperty A)
  (hPQ : ∀ (F : P.FullSubcategory) (x : C), Q (F.obj.toEnrichedFunctor.obj x))

local notation "E" => EnrichedCat.of SSet P.FullSubcategory
local notation "B" => EnrichedCat.of SSet Q.FullSubcategory

omit [ModelCategory SmallSimplicialCategory.{u}] in
/-- Changing the test shape commutes with the actual localized evaluation. -/
theorem localizedEvaluation_precomp {D D' : SmallSimplicialCategory.{u}}
    (p : D' ⟶ D) (z : (L).obj D ⟶ (L).obj E) :
    localizedEvaluation C P Q hPQ D' ((L).map p ≫ z) =
      (L).map (SimplicialCategoryProduct.map (𝟙 C) p) ≫ localizedEvaluation C P Q hPQ D z := by
  let e := SimplicialCategoryProduct.localizedLeftIso C
  simp only [localizedEvaluation, Functor.map_comp, Category.assoc]
  change e.inv.app D' ≫ ((L) ⋙ SimplicialCategoryProduct.localizedLeft C).map p ≫ _ =
    (SimplicialCategoryProduct.productLeft C ⋙ (L)).map p ≫ e.inv.app D ≫ _
  rw [e.inv.naturality_assoc]

include hW in
/-- It is enough to prove the evaluation bijection on cofibrant test shapes.
The change of test uses the product of the original replacement with the
identity of the indexing category. -/
theorem localizedEvaluation_bijective_of_cofibrant_tests
    (h : ∀ D : SmallSimplicialCategory.{u}, IsCofibrant D →
      Function.Bijective (localizedEvaluation C P Q hPQ D))
    (D : SmallSimplicialCategory.{u}) :
    Function.Bijective (localizedEvaluation C P Q hPQ D) := by
  let D' := CofibrantObject.HoCat.resolutionObj D
  let p := CofibrantObject.HoCat.pResolutionObj D
  have hp : W p := hW ▸ mem_weakEquivalences p
  let : IsIso ((L).map p) := Localization.inverts L W _ hp
  let : IsIso ((L).map (SimplicialCategoryProduct.map (𝟙 C) p)) :=
    Localization.inverts L W _ (SimplicialCategoryProduct.map_bergnerWeakEquivalences _ _
      ((W).id_mem _) hp)
  let e₁ := Iso.homCongr (asIso ((L).map p)).symm (Iso.refl ((L).obj E))
  let e₂ := Iso.homCongr (asIso ((L).map (SimplicialCategoryProduct.map (𝟙 C) p))).symm
    (Iso.refl ((L).obj B))
  have he (z : (L).obj D ⟶ (L).obj E) :
      localizedEvaluation C P Q hPQ D' (e₁ z) = e₂ (localizedEvaluation C P Q hPQ D z) := by
    change localizedEvaluation C P Q hPQ D' ((L).map p ≫ z ≫ 𝟙 _) =
      (L).map (SimplicialCategoryProduct.map (𝟙 C) p) ≫ localizedEvaluation C P Q hPQ D z ≫ 𝟙 _
    simpa only [Category.comp_id] using localizedEvaluation_precomp C P Q hPQ p z
  apply (e₂.bijective.of_comp_iff' _).1
  exact (congrArg Function.Bijective (funext he)).mp
    ((h D' inferInstance).comp e₁.bijective)

include hC hW in
/-- The small-chunk step of HTT 4.2.4.4, conditional on the bijectivity
of the actual localized evaluation from A.3.4.14. -/
theorem restrictionSmall_isCategoricalEquivalence_of_localizedEvaluation
    [IsFibrant E] [IsFibrant B] {S : SSet.{u}} (f : (R).obj S ⟶ C)
    (hf : W f)
    (heval : ∀ K : SSet.{u}, Function.Bijective (localizedEvaluation C P Q hPQ ((R).obj K))) :
    SimplicialMap.IsCategoricalEquivalence (restrictionSmall C P Q hPQ f) := by
  let r := restrictionSmall C P Q hPQ f
  let Y := (ihom S).obj ((N).obj B)
  let : ((N).obj B).Quasicategory := by
    let (x y : B) : (x ⟶[SSet.{u}] y).KanComplex := locallyKan_of_isFibrant hC hW B x y
    exact SimplicialNerve.quasicategory (ForgetEnrichment SSet B)
  let : Y.Quasicategory := quasicategory_ihom S _
  let : IsFibrant Y := joyalFibrant _
  let : ((N).obj E).Quasicategory := by
    let (x y : E) : (x ⟶[SSet.{u}] y).KanComplex := locallyKan_of_isFibrant hC hW E x y
    exact SimplicialNerve.quasicategory (ForgetEnrichment SSet E)
  let : IsFibrant ((N).obj E) := joyalFibrant _
  let : IsFibrant ((N).obj B) := joyalFibrant _
  apply (joyalModelCategory_weakEquivalences_iff r).1
  rw [← weakEquivalence_iff, weakEquivalence_iff_localization_isIso, isIso_iff_yoneda_map_bijective]
  intro X
  obtain ⟨K, rfl⟩ := (Localization.Construction.objEquiv (weakEquivalences SSet.{u})).surjective X
  let := joyal_isCofibrant K
  let e₁ := coherentAdjunctEquiv hW hC K E
  let e₂ := (localizedAdjunct (productQuillen S) K ((N).obj B)).trans
    (coherentAdjunctEquiv hW hC (S ⊗ K) B)
  let cmp := coherentRealizationProductComparison S K ≫ SimplicialCategoryProduct.map f (𝟙 ((R).obj K))
  have hcmp : W cmp :=
    (W).comp_mem _ _
      ((bergnerWeakEquivalences_iff _).2 (isGeometricEquivalence_coherentRealizationProductComparison S K))
      (SimplicialCategoryProduct.map_bergnerWeakEquivalences _ _ hf ((W).id_mem _))
  let : IsIso ((L).map cmp) := Localization.inverts L W _ hcmp
  let e₃ := Iso.homCongr (asIso ((L).map cmp)).symm
    (Iso.refl ((L).obj B))
  have he (z : (J).obj K ⟶ (J).obj ((N).obj E)) :
      e₂ (z ≫ (J).map r) = e₃ (localizedEvaluation C P Q hPQ ((R).obj K) (e₁ z)) := by
    obtain ⟨g, rfl⟩ := map_surjective_of_isLocalization J K ((N).obj E) z
    rw [← (J).map_comp]
    change coherentAdjunctEquiv hW hC (S ⊗ K) B
        (localizedAdjunct (productQuillen S) K ((N).obj B) ((J).map (g ≫ r))) = _
    rw [localizedAdjunct_map, coherentAdjunctEquiv_map]
    change (L).map ((coherentRealizationAdjunction.homEquiv _ B).symm
      (uncurry (g ≫ restrictionSmall C P Q hPQ f))) = _
    rw [localized_uncurry_restrictionSmall]
    change _ = (L).map cmp ≫ localizedEvaluation C P Q hPQ _
      (coherentAdjunctEquiv hW hC K E ((J).map g)) ≫ 𝟙 _
    rw [coherentAdjunctEquiv_map, Category.comp_id]
  apply (e₂.bijective.of_comp_iff' _).1
  change Function.Bijective (fun z ↦ e₂ (z ≫ (J).map r))
  exact (congrArg Function.Bijective (funext he)).mpr
    (e₃.bijective.comp ((heval K).comp e₁.bijective))

private def sameUniverseDown (S : SSet.{u}) : (SSet.uliftFunctor.{u, u}).obj S ≅ S :=
  NatIso.ofComponents (fun d ↦ (Equiv.ulift : ULift.{u} (S.obj d) ≃ S.obj d).toIso)
    (fun _ ↦ rfl)

omit [ModelCategory SmallSimplicialCategory.{u}] in
/-- In the common universe, both literal restriction maps agree under
precomposition with the canonical identification of the lifted shape. -/
private theorem restriction_eq_restrictionSmall_pre {S : SSet.{u}} (f : (R).obj S ⟶ C) :
    restriction C P Q hPQ f =
      restrictionSmall C P Q hPQ f ≫ (pre (sameUniverseDown S).hom).app ((N).obj B) := by
  apply uncurry_injective
  refine Eq.trans ?_ (uncurry_pre_app (C := SSet.{u}) (A := S)
    (X := (N).obj B) (Y := (N).obj E) (restrictionSmall C P Q hPQ f)
    (sameUniverseDown S).hom).symm
  rw [uncurry_restriction]
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨x, y⟩
  exact (uncurry_restrictionSmall_app C P Q hPQ f n x.down y).symm

include hC hW in
/-- The original restriction, with the Book's lifted shape, is a categorical
equivalence in the common universe whenever derived evaluation is bijective. -/
theorem restriction_isCategoricalEquivalence_of_localizedEvaluation
    [IsFibrant E] [IsFibrant B] {S : SSet.{u}} (f : (R).obj S ⟶ C) (hf : W f)
    (heval : ∀ K : SSet.{u}, Function.Bijective (localizedEvaluation C P Q hPQ ((R).obj K))) :
    SimplicialMap.IsCategoricalEquivalence (restriction C P Q hPQ f) := by
  let e := sameUniverseDown S
  let i : ihom S ≅ ihom ((SSet.uliftFunctor.{u, u}).obj S) :=
    ⟨pre e.hom, pre e.inv, by rw [← pre_map, e.inv_hom_id, pre_id],
      by rw [← pre_map, e.hom_inv_id, pre_id]⟩
  let : IsIso ((pre e.hom).app ((N).obj B)) := inferInstanceAs (IsIso ((i.app _).hom))
  rw [restriction_eq_restrictionSmall_pre]
  apply (joyalModelCategory_weakEquivalences_iff _).1
  have hr := restrictionSmall_isCategoricalEquivalence_of_localizedEvaluation hC hW C P Q hPQ f
    hf heval
  exact (weakEquivalences SSet.{u}).comp_mem _ _
    ((joyalModelCategory_weakEquivalences_iff _).2 hr)
    ((weakEquivalences SSet.{u}).of_isIso _)

end Restriction

section ProjectiveRestriction

open HigherToposTheory.EnrichedFunctorCategory

variable [ModelCategory SmallSimplicialCategory.{u}]
  (hC : cofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} bergnerGenerators)
  (hW : weakEquivalences SmallSimplicialCategory.{u} = W)
  (C : SmallSimplicialCategory.{u}) {A : Type u} [Category.{u} A]
  [EnrichedOrdinaryCategory SSet.{u} A] [ModelCategory A]
  (T : EnrichedTensors SSet.{u} A) (R₀ : EnrichedCotensors SSet.{u} A)
  (M : ProjectiveModel C T) (U : ObjectProperty A)

include hC hW in
/-- The exact projective restriction on the original bifibrant subcategories,
under the remaining localized evaluation assertion. -/
theorem projectiveBifibrantRestriction_isCategoricalEquivalence_of_localizedEvaluation
    (hT : letI := kanQuillenModelCategory.{u}; T.IsModelCompatible)
    {S : SSet.{u}} (f : (R).obj S ⟶ C) (hf : W f)
    (heval : letI := M.model
      ∀ D : SmallSimplicialCategory.{u},
        Function.Bijective (localizedEvaluation C (bifibrantDiagrams C U) (bifibrantObjects U)
          (fun F x ↦ ⟨F.property.1 x, ProjectiveModel.bifibrant_evaluation C T R₀ M F.obj
            F.property.2.1 F.property.2.2 x⟩) D)) :
    SimplicialMap.IsCategoricalEquivalence (projectiveBifibrantRestriction C T R₀ M U f) := by
  let := M.model
  let := kanQuillenModelCategory.{u}
  let E := EnrichedCat.of SSet.{u} (bifibrantDiagrams C U).FullSubcategory
  let B := EnrichedCat.of SSet.{u} (bifibrantObjects U).FullSubcategory
  let (F G : E) : (F ⟶[SSet.{u}] G).KanComplex := by
    let : IsCofibrant F.obj := F.property.2.1
    let : IsFibrant G.obj := G.property.2.2
    exact (diagramTensors T).kanComplex_hom (diagramCotensors R₀) M.compatible F.obj G.obj
  let (x y : B) : (x ⟶[SSet.{u}] y).KanComplex := by
    let : IsCofibrant x.obj := x.property.2.1
    let : IsFibrant y.obj := y.property.2.2
    exact T.kanComplex_hom R₀ hT x.obj y.obj
  let := isFibrant_of_locallyKan E hC hW
  let := isFibrant_of_locallyKan B hC hW
  exact restriction_isCategoricalEquivalence_of_localizedEvaluation hC hW C _ _ _ f hf
    (fun X ↦ heval ((R).obj X))

end ProjectiveRestriction

end

end HigherToposTheory.StrictSimplicialDiagrams
