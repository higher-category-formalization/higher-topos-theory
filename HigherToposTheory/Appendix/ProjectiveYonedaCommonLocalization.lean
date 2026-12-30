module

public import HigherToposTheory.Appendix.ProjectiveYonedaDerivedTransition
import all HigherToposTheory.Appendix.ProjectiveYonedaStrictificationComparison
public import HigherToposTheory.Chapter1.QuillenAdjunctionLocalization
import HigherToposTheory.Chapter1.BousfieldLocalizationDerived
import all HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.CombinatorialModelPresentability
import HigherToposTheory.Chapter5.DerivedQuillenHomotopyCategories
import HigherToposTheory.Chapter5.EdgeFunctorAdjoints
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import HigherToposTheory.Chapter7.LeftAdjointableSquares
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Common localization for weighted realizations

Two weighted Quillen adjunctions on the canonical projective source induce a common left
Bousfield localization when their derived left functors agree under a target equivalence
and the first derived right functor is fully faithful.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory SSet
open HigherToposTheory HigherToposTheory.ProjectiveYoneda
open HigherToposTheory.CombinatorialModelPresentability HigherToposTheory.PresheafModels
open HigherToposTheory.EnrichedPresheafWeightedRealization
open scoped MonoidalCategory Simplicial SimplicialSelfEnrichment

noncomputable section

namespace HigherToposTheory.ProjectiveYoneda

universe u v w a b

attribute [local instance] kanQuillenModelCategory
set_option backward.isDefEq.respectTransparency false

set_option hygiene false in
local notation "Index" => realizationSingularCategory
set_option hygiene false in
local notation "Pr" => EnrichedPresheaf SSet.{u}
set_option hygiene false in
local notation "U" => ForgetEnrichment SSet.{u}

variable (K : SSet.{u})

local instance : ModelCategory (EnrichedPresheaf SSet.{u} (realizationSingularCategory K)) :=
  (strictPresheafModel (realizationSingularCategory K)).model
local instance : ModelCategory (ForgetEnrichment SSet.{u}
    (EnrichedPresheaf SSet.{u} (realizationSingularCategory K))) :=
  transportModelToForgetEnrichment (Pr (Index K))

/-- The ordinary adjunction of the actual weighted enriched pair on forgetting enrichment. -/
def realizationAdjunctionOnForgetEnrichment {D : Type v} [Category.{a} D]
    [EnrichedOrdinaryCategory SSet.{u} D]
    [HasColimitsOfShape (Discrete (Index K)) D]
    [HasColimitsOfShape (Discrete (Index K × Index K)) D] [HasCoequalizers D]
    (T : EnrichedTensors SSet.{u} D) (S : EnrichedCotensors SSet.{u} D)
    (g : EnrichedFunctor SSet.{u} (Index K) D) :
    (realizationEnriched T g S).forget ⊣ (coefficientEnriched g).forget := by
  exact realizationForgetAdjunction K T S g

/-- The Quillen structure on the ordinary adjunction of the actual weighted enriched pair. -/
theorem realizationQuillenOnForgetEnrichment {D : Type v} [Category.{a} D]
    [EnrichedOrdinaryCategory SSet.{u} D] [ModelCategory D]
    [HasColimitsOfShape (Discrete (Index K)) D]
    [HasColimitsOfShape (Discrete (Index K × Index K)) D] [HasCoequalizers D]
    (T : EnrichedTensors SSet.{u} D) (S : EnrichedCotensors SSet.{u} D)
    (g : EnrichedFunctor SSet.{u} (Index K) D) (hD : IsSimplicialModelCategory.{u} D)
    (hg : ∀ x, IsCofibrant (g.obj x)) :
    letI := CombinatorialModelPresentability.ForgetEnrichmentModelTransport.transportModelToForgetEnrichment D
    IsQuillenAdjunction (realizationAdjunctionOnForgetEnrichment K T S g) := by
  exact realizationForgetQuillen K T S g hD hg

set_option hygiene false in
local notation "qM" => realizationQuillenOnForgetEnrichment K TM SM gM hM hgM
set_option hygiene false in
local notation "qN" => realizationQuillenOnForgetEnrichment K TN SN gN hN hgN
local notation "W[" C "]" => weakEquivalences (U C)

section CommonSource

variable {M : Type v} {N : Type w}
  [Category.{a} M] [EnrichedOrdinaryCategory SSet.{u} M] [ModelCategory M]
  [Category.{b} N] [EnrichedOrdinaryCategory SSet.{u} N] [ModelCategory N]
  [HasColimitsOfShape (Discrete (Index K)) M]
  [HasColimitsOfShape (Discrete (Index K × Index K)) M] [HasCoequalizers M]
  [HasColimitsOfShape (Discrete (Index K)) N]
  [HasColimitsOfShape (Discrete (Index K × Index K)) N] [HasCoequalizers N]

local instance : ModelCategory (ForgetEnrichment SSet.{u} M) :=
  ForgetEnrichmentModelTransport.transportModelToForgetEnrichment M
local instance : ModelCategory (ForgetEnrichment SSet.{u} N) :=
  ForgetEnrichmentModelTransport.transportModelToForgetEnrichment N

variable (TM : EnrichedTensors SSet.{u} M) (SM : EnrichedCotensors SSet.{u} M)
  (gM : EnrichedFunctor SSet.{u} (Index K) M) (hM : IsSimplicialModelCategory.{u} M)
  (hgM : ∀ x, IsCofibrant (gM.obj x))
  (TN : EnrichedTensors SSet.{u} N) (SN : EnrichedCotensors SSet.{u} N)
  (gN : EnrichedFunctor SSet.{u} (Index K) N) (hN : IsSimplicialModelCategory.{u} N)
  (hgN : ∀ x, IsCofibrant (gN.obj x))

/-- A comparison of the actual total derived left functors identifies the maps they invert. -/
theorem realizationDerivedInverted_eq
    (E : (W[M]).Localization ≌ (W[N]).Localization)
    (comparison : (qM).leftDerived ⋙ E.functor ≅ (qN).leftDerived) :
    (qM).leftDerivedInverted = (qN).leftDerivedInverted := by
  ext X Y f
  let k := (W[Pr (Index K)]).Q.map f
  change IsIso ((qM).leftDerived.map k) ↔ IsIso ((qN).leftDerived.map k)
  have naturality := comparison.hom.naturality k
  change E.functor.map ((qM).leftDerived.map k) ≫ comparison.hom.app _ =
    comparison.hom.app _ ≫ (qN).leftDerived.map k at naturality
  calc
    IsIso ((qM).leftDerived.map k) ↔ IsIso (E.functor.map ((qM).leftDerived.map k)) :=
      ⟨fun _ ↦ E.functor.map_isIso _, fun _ ↦ isIso_of_reflects_iso _ E.functor⟩
    _ ↔ IsIso (E.functor.map ((qM).leftDerived.map k) ≫ comparison.hom.app _) :=
      (isIso_comp_right_iff _ _).symm
    _ ↔ IsIso (comparison.hom.app _ ≫ (qN).leftDerived.map k) :=
      Iff.of_eq (congrArg IsIso naturality)
    _ ↔ _ := isIso_comp_left_iff _ _

-- A second right-derived full faithfulness premise follows from the same comparison.
private theorem secondRightDerivedFullyFaithful
    (E : (W[M]).Localization ≌ (W[N]).Localization)
    (comparison : (qM).leftDerived ⋙ E.functor ≅ (qN).leftDerived)
    (hFull : (qM).rightDerived.Full) (hFaithful : (qM).rightDerived.Faithful) :
    (qN).rightDerived.Full ∧ (qN).rightDerived.Faithful := by
  let adj := ((qM).derivedAdjunction.comp E.toAdjunction).ofNatIsoLeft comparison
  let iso := adj.rightAdjointUniq (qN).derivedAdjunction
  exact ⟨Functor.Full.of_iso iso, Functor.Faithful.of_iso iso⟩

omit [ModelCategory M] in
private theorem weightedEnrichedMate
    (T : EnrichedTensors SSet.{u} M) (S : EnrichedCotensors SSet.{u} M)
    (g : EnrichedFunctor SSet.{u} (Index K) M) (X : U (Pr (Index K))) (Z : U M) :
    IsIso (enrichedAdjunctionHom (realizationAdjunctionOnForgetEnrichment K T S g) X Z) := by
  let P := Pr (Index K)
  let F := realizationEnriched T g S
  let G := coefficientEnriched g
  let E := forgetEnrichmentEquiv P
  let H := ForgetEnrichmentModelTransport.forgetEnrichmentEquiv M
  let a := realizationForgetAdjunction K T S g
  let q := realizationAdjunction T g
  let p := E.functor.obj X
  let z := H.functor.obj Z
  let η := q.unit.app p
  have unitEq : E.functor.map (a.unit.app X) = η := by
    change E.functor.map (a.unit.app X) = q.unit.app p
    rw [← Adjunction.homEquiv_id, ← Adjunction.homEquiv_id]
    simp only [a, realizationForgetAdjunction, Adjunction.mkOfHomEquiv_homEquiv,
      Equiv.trans_apply]
    change E.functor.map (E.fullyFaithfulFunctor.homEquiv.symm
      (q.homEquiv p (H.functor.obj (F.forget.obj X)) (H.functor.map (𝟙 (F.forget.obj X))))) = _
    refine (E.fullyFaithfulFunctor.map_preimage _).trans ?_
    exact congrArg (q.homEquiv p _) (H.functor.map_id _)
  have unitGrade : eId SSet.{u} (realization T g p) ≫
      (enrichedHomIso T g S p (realization T g p)).hom = eHomEquiv SSet.{u} η := by
    rw [← eHomEquiv_id, eHomEquiv_homEquiv]
    rfl
  have unitInv : eHomEquiv SSet.{u} η ≫
      (enrichedHomIso T g S p (realization T g p)).inv = eId SSet.{u} (realization T g p) := by
    rw [← unitGrade, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let i := enrichedHomIso T g S p z
  have mateInv : (G.map (realization T g p) z ≫ eHomWhiskerRight SSet.{u} η (G.obj z)) ≫ i.inv =
      𝟙 _ := by
    have h := enrichedHomIso_inv_naturality_target T g S p (realization T g p) z
    let uη := eHomEquiv SSet.{u} η
    let V := (realization T g p ⟶[SSet.{u}] z)
    have eq := congrArg (fun m ↦ (λ_ V).inv ≫ (uη ▷ V) ≫ m) h
    erw [← comp_whiskerRight_assoc, show uη ≫ _ = _ from unitInv, e_id_comp,
      ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc] at eq
    exact eq.symm
  have mate : G.map (realization T g p) z ≫ eHomWhiskerRight SSet.{u} η (G.obj z) = i.hom :=
    (cancel_mono i.inv).1 (mateInv.trans i.hom_inv_id.symm)
  have nativeUnit : eHomEquiv (C := U P) SSet.{u} (a.unit.app X) = eHomEquiv SSet.{u} η := by
    rw [← unitEq]
    exact ((eHomEquiv (C := P) SSet.{u}).apply_symm_apply _).symm
  change IsIso (G.map (realization T g p) z ≫ eHomWhiskerRight SSet.{u}
    (a.unit.app X) (ForgetEnrichment.of SSet.{u} (G.obj z)))
  have whisker : eHomWhiskerRight SSet.{u} (a.unit.app X)
      (ForgetEnrichment.of SSet.{u} (G.obj z)) = eHomWhiskerRight SSet.{u} η (G.obj z) := by
    simp only [eHomWhiskerRight]
    rw [nativeUnit]
    rfl
  rw [whisker, mate]
  infer_instance

private def leftDerivedThroughLocalization {C D : Type*} [Category C] [Category D]
    [original : ModelCategory C] [target : ModelCategory D] {F : C ⥤ D} {G : D ⥤ C}
    {adj : F ⊣ G} (q : IsQuillenAdjunction adj) (loc : LeftBousfieldLocalization C)
    (j : @IsQuillenAdjunction C D _ _ loc.model target F G adj) :
    loc.leftDerivedIdentity ⋙ @IsQuillenAdjunction.leftDerived C D _ _ loc.model target F G adj j ≅
      q.leftDerived := by
  let J := @IsQuillenAdjunction.leftDerived C D _ _ loc.model target F G adj j
  let c := @IsQuillenAdjunction.leftComparison C D _ _ loc.model target F G adj j
  let α := (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight loc.leftDerivedIdentityIso.hom J ≫ c
  let : (loc.leftDerivedIdentity ⋙ J).IsLeftDerivedFunctor α (weakEquivalences C) :=
    q.derivesLeft.isLeftDerivedFunctor_of_isIso α fun X ↦ by
      let x : C := X.obj
      have hcof : modelCofibrations original (initial.to x) := X.property.mem
      have hcof' : modelCofibrations loc.model (initial.to x) := by
        rw [loc.cofibrations_eq]
        exact hcof
      have hX : @IsCofibrant C _ loc.model.categoryWithCofibrations _ x := by
        let : ModelCategory C := loc.model
        exact (isCofibrant_iff _).2 ⟨hcof'⟩
      have : IsIso (c.app x) :=
        @IsQuillenAdjunction.isIso_leftComparison C D _ _ loc.model target F G adj j x hX
      change IsIso (𝟙 _ ≫ J.map (loc.leftDerivedIdentityIso.hom.app x) ≫ c.app x)
      infer_instance
  exact Functor.leftDerivedUnique _ _ α q.leftComparison (weakEquivalences C)

/-- A single left Bousfield localization makes both weighted adjunctions Quillen equivalences. -/
theorem exists_commonWeightedLocalization
    (hCombM : IsCombinatorialModelCategory.{u} M)
    (E : (W[M]).Localization ≌ (W[N]).Localization)
    (comparison : (qM).leftDerived ⋙ E.functor ≅ (qN).leftDerived)
    (hFull : (qM).rightDerived.Full) (hFaithful : (qM).rightDerived.Faithful) :
    ∃ loc : LeftBousfieldLocalization (U (Pr (Index K))),
      modelWeakEquivalences loc.model = (qM).leftDerivedInverted ∧
      modelWeakEquivalences loc.model = (qN).leftDerivedInverted ∧
      (letI := loc.model; IsCombinatorialModelCategory.{u} (U (Pr (Index K)))) ∧
      (letI := loc.model; IsSimplicialModelCategory.{u} (U (Pr (Index K)))) ∧
      (letI := loc.model; IsLeftProper (U (Pr (Index K)))) ∧
      (letI := loc.model
       ∃ jM : IsQuillenAdjunction (realizationAdjunctionOnForgetEnrichment K TM SM gM),
       ∃ jN : IsQuillenAdjunction (realizationAdjunctionOnForgetEnrichment K TN SN gN),
         jM.leftDerived.IsEquivalence ∧ jN.leftDerived.IsEquivalence ∧
           Nonempty (jM.leftDerived ⋙ E.functor ≅ jN.leftDerived)) := by
  let P := Pr (Index K)
  let original : ModelCategory (U P) := inferInstance
  let first := qM
  let second := qN
  have hP := strictPresheafModel_isCombinatorial_leftProper_simplicial (Index K)
  have hL : IsLeftProper (U P) := isLeftProper_forgetEnrichment P hP.2.1
  have hCombP : IsCombinatorialModelCategory.{u} (U P) :=
    isCombinatorialModelCategory_forgetEnrichment P hP.1
  have hCombMU : IsCombinatorialModelCategory.{u} (U M) :=
    ForgetEnrichmentModelTransport.isCombinatorialModelCategory_forgetEnrichment M hCombM
  have : IsLocallyPresentable.{u} (U P) := hCombP.isLocallyPresentable
  have : IsLocallyPresentable.{u} (U M) := hCombMU.isLocallyPresentable
  obtain ⟨TP, hTP⟩ := forgetIsSimplicialModel (E := P) hP.2.2
  obtain ⟨TU, hTU⟩ := forgetIsSimplicialModel hM
  obtain ⟨I, -, _, _, hI, -, -, -⟩ := hCombP.exists_generators
  obtain ⟨I', J', _, _, hI', hJ', -, -⟩ := hCombMU.exists_generators
  obtain ⟨model, hcof, hw, -, ⟨I₀, hI₀s, hI₀⟩, ⟨J₀, hJ₀s, hJ₀⟩, hT, hLM, jM, hEqM⟩ :=
    exists_quillenAdjunctionLocalization.{u} TP TU hTP hTU hL I hI I' J' hI' hJ' (qM)
      (weightedEnrichedMate K TM SM gM)
  let : ModelCategory (U P) := original
  have hwM : modelWeakEquivalences model = first.leftDerivedInverted := by
    ext X Y f
    exact hw f
  have hwN : modelWeakEquivalences model = second.leftDerivedInverted :=
    hwM.trans (realizationDerivedInverted_eq K TM SM gM hM hgM TN SN gN hN hgN E comparison)
  let loc : LeftBousfieldLocalization (U P) :=
    ⟨model, by ext X Y f; exact hcof f,
      hwM ▸ first.weakEquivalences_le_leftDerivedInverted⟩
  let jN := second.of_le_leftDerivedInverted loc hL hwN.le
  obtain ⟨_, _⟩ := secondRightDerivedFullyFaithful K TM SM gM hM hgM TN SN gN hN hgN E
    comparison hFull hFaithful
  have hEqN := second.isEquivalence_leftDerived_of_eq_leftDerivedInverted loc hwN jN
  have hCombLoc : @IsCombinatorialModelCategory.{u} (U P) _ model :=
    @IsCombinatorialModelCategory.mk (U P) _ model hCombP.isLocallyPresentable
      ⟨I₀, hI₀s, hI₀⟩ ⟨J₀, hJ₀s, hJ₀⟩
  let a := leftDerivedThroughLocalization first loc jM
  let b := leftDerivedThroughLocalization second loc jN
  let JM := @IsQuillenAdjunction.leftDerived (U P) (U M) _ _ loc.model _ _ _ _ jM
  let compare := (Functor.associator loc.leftDerivedIdentity JM E.functor).symm ≪≫
    Functor.isoWhiskerRight a E.functor ≪≫ comparison ≪≫ b.symm
  let ff := Localization.fullyFaithfulWhiskeringLeft loc.leftDerivedIdentity
    ((modelWeakEquivalences loc.model).map (weakEquivalences (U P)).Q) (W[N]).Localization
  exact ⟨loc, hwM, hwN, hCombLoc, ⟨TP, hT⟩, hLM, jM, jN, hEqM ⟨hFull, hFaithful⟩, hEqN,
    ⟨ff.preimageIso compare⟩⟩

end CommonSource

open HigherToposTheory.SplitUniverseQuillen
open ObjectPresentation (nerve bifibrantNerveToLocalization)
open LeanFormalizations.Quasicategories EquivalenceCylinderBoundaryReduction

private theorem homotopyCategoryComparison {A B : SSet.{v}} [B.Quasicategory]
    {f g : A ⟶ B} (h : AreHomotopic f g) :
    Nonempty (mapHomotopyCategory f ≅ mapHomotopyCategory g) := by
  obtain ⟨H, h₀, h₁, hH⟩ := exists_equivalenceCylinder_of_homotopic h
  let η := simplicialHomotopyOfCylinder H h₀ h₁
  refine ⟨homotopyNatIsoOfHomotopy η fun x ↦ ?_⟩
  apply (isIso_homMk_iff_same_edge _).1
  have he : (Edge.ofSimplicialObjectHomotopy η.toSimplicialObjectHomotopy x).edge =
      cylinderEdge H x := by
    apply SSet.yonedaEquiv.symm.injective
    rw [simplicialHomotopy_component_yoneda η, cylinderEdge, Equiv.symm_apply_apply]
    rfl
  rw [he]
  exact (isEquivalenceCylinder_iff H).1 hH x

variable {M N : Type (u + 1)}
  [Category.{u} M] [EnrichedOrdinaryCategory SSet.{u} M] [ModelCategory M]
  [Category.{u} N] [EnrichedOrdinaryCategory SSet.{u} N] [ModelCategory N]
  [HasColimitsOfShape (Discrete (Index K)) M]
  [HasColimitsOfShape (Discrete (Index K × Index K)) M] [HasCoequalizers M]
  [HasColimitsOfShape (Discrete (Index K)) N]
  [HasColimitsOfShape (Discrete (Index K × Index K)) N] [HasCoequalizers N]

local instance : ModelCategory (ForgetEnrichment SSet.{u} M) := transportModelToForgetEnrichment M
local instance : ModelCategory (ForgetEnrichment SSet.{u} N) := transportModelToForgetEnrichment N

variable (TM : EnrichedTensors SSet.{u} M) (SM : EnrichedCotensors SSet.{u} M)
  (gM : EnrichedFunctor SSet.{u} (Index K) M) (hM : IsSimplicialModelCategory.{u} M)
  (hgM : ∀ x, IsCofibrant (gM.obj x))
  (TN : EnrichedTensors SSet.{u} N) (SN : EnrichedCotensors SSet.{u} N)
  (gN : EnrichedFunctor SSet.{u} (Index K) N) (hN : IsSimplicialModelCategory.{u} N)
  (hgN : ∀ x, IsCofibrant (gN.obj x))

set_option hygiene false in
local notation "BN" => ObjectPresentation.nerve.{u, u + 1}

private theorem realizationLeftDerivedComparison
    {D : Type (u + 1)} [Category.{u} D] [EnrichedOrdinaryCategory SSet.{u} D] [ModelCategory D]
    [HasColimitsOfShape (Discrete (Index K)) D]
    [HasColimitsOfShape (Discrete (Index K × Index K)) D] [HasCoequalizers D]
    (T : EnrichedTensors SSet.{u} D) (S : EnrichedCotensors SSet.{u} D)
    (g : EnrichedFunctor SSet.{u} (Index K) D) (hD : IsSimplicialModelCategory.{u} D)
    (hg : ∀ x, IsCofibrant (g.obj x))
    {f : projectivePresheafNerve K ⟶ BN (BifibrantCategory D)}
    (hf : (realizationDerivedAdjunctionOnNerves K T S g hD hg).IsAssociatedLeft f) :
    Nonempty (bifibrantNerveToLocalization
        (forgetIsSimplicialModel (E := Pr (Index K))
          (strictPresheafModel_isCombinatorial_leftProper_simplicial (Index K)).2.2) ⋙
        (realizationQuillenOnForgetEnrichment K T S g hD hg).leftDerived ≅
      mapHomotopyCategory f ⋙ bifibrantNerveToLocalization (forgetIsSimplicialModel hD)) := by
  let H := realizationDerivedAdjunctionOnNerves K T S g hD hg
  let : (projectivePresheafNerve K).Quasicategory := H.sourceQuasicategory
  let : (BN (BifibrantCategory D)).Quasicategory := H.targetQuasicategory
  obtain ⟨_, hr⟩ := H.exists_isAssociatedRight H.cartesian
  obtain ⟨⟨P, hP⟩, ⟨Q, hQ⟩⟩ := And.intro hf hr
  obtain ⟨α, -⟩ := ObjectPresentation.exists_derivedFunctor_comparison_onNerves
    (adj := realizationForgetAdjunction K T S g) (realizationForgetQuillen K T S g hD hg)
    (realizationObjectAdjunction T g S)
    (forgetIsSimplicialModel (E := Pr (Index K))
      (strictPresheafModel_isCombinatorial_leftProper_simplicial (Index K)).2.2)
    (forgetIsSimplicialModel hD) P hP Q hQ
  exact ⟨α⟩

/-- HTT 5.5.1.1 (1) ⇒ (5), applied to the original bifibrant nerve.
A coherent identification with the localized Yoneda generators identifies the actual
weighted left derived functor with the reflector after strictification. Its right
adjoint is the right adjoint of that reflector transported to the model localizations. -/
theorem weightedDerivedCounit_of_presheafReflector
    (T : EnrichedTensors SSet.{u} M) (S : EnrichedCotensors SSet.{u} M)
    (g : EnrichedFunctor SSet.{u} (realizationSingularCategory K) M)
    (hM : IsSimplicialModelCategory.{u} M)
    (hg : ∀ x, IsCofibrant (g.obj x)) (hBif : ∀ x, Bifibrant M (g.obj x))
    (hPresentable : IsPresentableQuasicategory.{u, u + 1}
      (BN (BifibrantCategory M)))
    {L : printedPresheaves K ⟶ BN (BifibrantCategory M)}
    {R : BN (BifibrantCategory M) ⟶ printedPresheaves K}
    (hAdj : letI := (realizationDerivedAdjunctionOnNerves K T S g hM hg).targetQuasicategory
      IsQuasicategoryLeftAdjoint L R)
    (hR : SimplicialMap.IsFullyFaithful R)
    (hGenerators : letI := (realizationDerivedAdjunctionOnNerves K T S g hM hg).targetQuasicategory
      AreHomotopic (projectiveYonedaCoefficientDiagram K g hBif) (printedYonedaEmbedding K ≫ L)) :
    IsIso (realizationQuillenOnForgetEnrichment K T S g hM hg).derivedAdjunction.counit := by
  let H := realizationDerivedAdjunctionOnNerves K T S g hM hg
  let : (projectivePresheafNerve K).Quasicategory := H.sourceQuasicategory
  let : (BN (BifibrantCategory M)).Quasicategory := H.targetQuasicategory
  let s := projectiveYonedaStrictification K
  have hs : categoricalEquivalences s :=
    (projectiveYonedaStrictification_isCategoricalEquivalence K).categoricalEquivalences
  let : (mapHomotopyCategory s).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences hs
  let : (printedPresheaves K).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨f, hf⟩ := H.exists_isAssociatedLeft H.cocartesian
  have hColimits : PresheafUniversalProperty.PreservesSmallColimits.{u} (s ≫ L) := by
    intro J _ c hc
    rw [← Category.assoc]
    exact hAdj.isColimitDiagram_comp _ ((isColimitDiagram_comp_iff_of_categoricalEquivalences hs _).2 hc)
  have h : AreHomotopic f (s ≫ L) := by
    apply areHomotopic_realizationDerived_of_generators K T S g hM hg hBif hf hPresentable hColimits
    rw [← Category.assoc, projectiveYonedaDiagram_comp_strictification]
    exact hGenerators
  obtain ⟨θ⟩ := homotopyCategoryComparison h
  obtain ⟨a⟩ := realizationLeftDerivedComparison K T S g hM hg hf
  obtain ⟨adj⟩ := hAdj.nonempty_adjunction
  obtain ⟨ff⟩ := hR.ordinary
  let := ff.full
  let := ff.faithful
  let q := realizationQuillenOnForgetEnrichment K T S g hM hg
  let kP := bifibrantNerveToLocalization
    (forgetIsSimplicialModel (E := EnrichedPresheaf SSet.{u} (realizationSingularCategory K))
      (strictPresheafModel_isCombinatorial_leftProper_simplicial (realizationSingularCategory K)).2.2)
  let kM := bifibrantNerveToLocalization (forgetIsSimplicialModel hM)
  let α := a ≪≫ Functor.isoWhiskerRight
    (θ ≪≫ IntervalCorrespondence.mapHomotopyCategoryCompIso s L) kM
  let β : q.leftDerived ≅
      ((kP.asEquivalence.inverse ⋙ mapHomotopyCategory s) ⋙ mapHomotopyCategory L) ⋙ kM :=
    (Functor.isoWhiskerRight kP.asEquivalence.counitIso.symm q.leftDerived) ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft kP.asEquivalence.inverse α ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Functor.associator _ _ _).symm kM
  let eP := kP.asEquivalence.symm.trans (mapHomotopyCategory s).asEquivalence
  let reference := ((eP.toAdjunction.comp adj).comp kM.asEquivalence.toAdjunction).ofNatIsoLeft β.symm
  let comparison := reference.rightAdjointUniq q.derivedAdjunction
  let := Functor.Full.of_iso comparison
  let := Functor.Faithful.of_iso comparison
  exact q.derivedAdjunction.counit_isIso_of_R_fully_faithful

/-- The ordinary equivalence induced by a categorical equivalence of the actual native targets. -/
def weightedTargetHomotopyEquivalence {e : BN (BifibrantCategory M) ⟶ BN (BifibrantCategory N)}
    (hM : IsSimplicialModelCategory.{u} M) (hN : IsSimplicialModelCategory.{u} N)
    (he : categoricalEquivalences e) : (W[M]).Localization ≌ (W[N]).Localization := by
  let kM := bifibrantNerveToLocalization (forgetIsSimplicialModel hM)
  let kN := bifibrantNerveToLocalization (forgetIsSimplicialModel hN)
  let : (BN (BifibrantCategory M)).Quasicategory :=
    CombinatorialModelPresentability.bifibrantNerve_quasicategory M (forgetIsSimplicialModel hM)
  let : (BN (BifibrantCategory N)).Quasicategory :=
    CombinatorialModelPresentability.bifibrantNerve_quasicategory N (forgetIsSimplicialModel hN)
  let : (mapHomotopyCategory e).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences he
  exact kM.asEquivalence.symm.trans ((mapHomotopyCategory e).asEquivalence.trans kN.asEquivalence)

/-- The coherent comparison of the two actual derived transitions induces an ordinary
comparison on the weak-equivalence localizations, under the same target equivalence. -/
theorem nonempty_weightedDerivedComparison
    (hBifM : ∀ x, Bifibrant M (gM.obj x)) (hBifN : ∀ x, Bifibrant N (gN.obj x))
    (hPresentable : IsPresentableQuasicategory.{u, u + 1} (BN (BifibrantCategory N)))
    {e : BN (BifibrantCategory M) ⟶ BN (BifibrantCategory N)} (he : categoricalEquivalences e)
    (hGenerators : AreHomotopic (projectiveYonedaCoefficientDiagram K gM hBifM ≫ e)
      (projectiveYonedaCoefficientDiagram K gN hBifN)) :
    Nonempty ((qM).leftDerived ⋙ (weightedTargetHomotopyEquivalence hM hN he).functor ≅
      (qN).leftDerived) := by
  let HM := realizationDerivedAdjunctionOnNerves K TM SM gM hM hgM
  let HN := realizationDerivedAdjunctionOnNerves K TN SN gN hN hgN
  let : (projectivePresheafNerve K).Quasicategory := HM.sourceQuasicategory
  let : (BN (BifibrantCategory M)).Quasicategory := HM.targetQuasicategory
  let : (BN (BifibrantCategory N)).Quasicategory := HN.targetQuasicategory
  obtain ⟨f, hf⟩ := HM.exists_isAssociatedLeft HM.cocartesian
  obtain ⟨g, hg⟩ := HN.exists_isAssociatedLeft HN.cocartesian
  have h := areHomotopic_realizationDerived_comp_of_generators K TM SM gM hM hgM hBifM
    TN SN gN hN hgN hBifN hf hg hPresentable he hGenerators
  obtain ⟨θ⟩ := homotopyCategoryComparison h
  obtain ⟨a⟩ := realizationLeftDerivedComparison K TM SM gM hM hgM hf
  obtain ⟨b⟩ := realizationLeftDerivedComparison K TN SN gN hN hgN hg
  let kP := bifibrantNerveToLocalization (forgetIsSimplicialModel (E := Pr (Index K))
    (strictPresheafModel_isCombinatorial_leftProper_simplicial (Index K)).2.2)
  let kM := bifibrantNerveToLocalization (forgetIsSimplicialModel hM)
  let kN := bifibrantNerveToLocalization (forgetIsSimplicialModel hN)
  let : (mapHomotopyCategory e).IsEquivalence := isEquivalence_hoFunctor_map_of_categoricalEquivalences he
  let E := weightedTargetHomotopyEquivalence hM hN he
  let eComp : kM ⋙ E.functor ≅ mapHomotopyCategory e ⋙ kN :=
    kM.asEquivalence.funInvIdAssoc (mapHomotopyCategory e ⋙ kN)
  let compare : kP ⋙ ((qM).leftDerived ⋙ E.functor) ≅ kP ⋙ (qN).leftDerived :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight a E.functor ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ eComp ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((IntervalCorrespondence.mapHomotopyCategoryCompIso f e).symm ≪≫ θ) kN ≪≫
    b.symm
  let ff := (kP.asEquivalence.congrLeft (E := (W[N]).Localization)).symm.fullyFaithfulFunctor
  exact ⟨ff.preimageIso compare⟩

/-- Coherent agreement on the canonical projective generators produces a single source
localization for both actual weighted Quillen adjunctions. Their localized left derived
functors compare under the equivalence induced by the specified native target map. -/
theorem exists_commonWeightedLocalization_of_generators
    (hCombM : IsCombinatorialModelCategory.{u} M)
    (hBifM : ∀ x, Bifibrant M (gM.obj x)) (hBifN : ∀ x, Bifibrant N (gN.obj x))
    (hPresentable : IsPresentableQuasicategory.{u, u + 1} (BN (BifibrantCategory N)))
    {e : BN (BifibrantCategory M) ⟶ BN (BifibrantCategory N)} (he : categoricalEquivalences e)
    (hGenerators : AreHomotopic (projectiveYonedaCoefficientDiagram K gM hBifM ≫ e)
      (projectiveYonedaCoefficientDiagram K gN hBifN))
    (hFull : (qM).rightDerived.Full) (hFaithful : (qM).rightDerived.Faithful) :
    ∃ loc : LeftBousfieldLocalization (U (Pr (Index K))),
      modelWeakEquivalences loc.model = (qM).leftDerivedInverted ∧
      modelWeakEquivalences loc.model = (qN).leftDerivedInverted ∧
      (letI := loc.model; IsCombinatorialModelCategory.{u} (U (Pr (Index K)))) ∧
      (letI := loc.model; IsSimplicialModelCategory.{u} (U (Pr (Index K)))) ∧
      (letI := loc.model; IsLeftProper (U (Pr (Index K)))) ∧
      (letI := loc.model
       ∃ jM : IsQuillenAdjunction (realizationAdjunctionOnForgetEnrichment K TM SM gM),
       ∃ jN : IsQuillenAdjunction (realizationAdjunctionOnForgetEnrichment K TN SN gN),
         jM.leftDerived.IsEquivalence ∧ jN.leftDerived.IsEquivalence ∧
           Nonempty (jM.leftDerived ⋙ (weightedTargetHomotopyEquivalence hM hN he).functor ≅
             jN.leftDerived)) := by
  obtain ⟨comparison⟩ := nonempty_weightedDerivedComparison K TM SM gM hM hgM TN SN gN hN hgN
    hBifM hBifN hPresentable he hGenerators
  exact exists_commonWeightedLocalization K TM SM gM hM hgM TN SN gN hN hgN hCombM
    (weightedTargetHomotopyEquivalence hM hN he) comparison hFull hFaithful

end HigherToposTheory.ProjectiveYoneda
