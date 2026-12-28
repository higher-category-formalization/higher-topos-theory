module

public import HigherToposTheory.Chapter7.HypercoverLocalizationCylinder
import all HigherToposTheory.Chapter7.HypercoverLocalizationCylinder
public import HigherToposTheory.Chapter7.HypercoverReflectorFinality
public import HigherToposTheory.Chapter7.HypercoverShapeCoefficients
public import HigherToposTheory.Chapter6.SpacesUniverseEmbedding
import all HigherToposTheory.Chapter6.SpacesUniverseEmbedding
import all HigherToposTheory.Chapter5.YonedaValueUniverse
import all HigherToposTheory.Chapter6.HypercompleteProperBaseChangeCounterexample
import all HigherToposTheory.Chapter7.SheafStalks
public import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
public import HigherToposTheory.Chapter7.PresheafToposProducts
public import HigherToposTheory.Chapter6.LocalicSheafEquivalence
public import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
import all HigherToposTheory.Chapter7.HypercoverReflectorFinality
import all HigherToposTheory.Chapter6.LocalModelStructure.SieveComparison
import all HigherToposTheory.Chapter4.StrictEnrichedDiagramCurrying
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import HigherToposTheory.Chapter1.GeometricRealizationUniverse
import HigherToposTheory.Chapter7.PresheafHomotopyDimension
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import LeanFormalizations.Quasicategories.KanQuillenCriterion

/-!
# The native global-sections endpoint of the fixed hypercover comparison

The augmentation value of the chosen local coefficient presents the right
mapping space from the localized terminal representable to the inverse image
of the original Kan coefficient under global sections.
-/

public section

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra MorphismProperty
open MonoidalCategory MonoidalClosed LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.StrictHypercoverMapping

open LocalModelStructure HypercoverFiniteRefinement FilteredDiagonalBaseChange PresheafToposProducts
open StrictSimplicialDiagrams EnrichedFunctorCategory

universe u

attribute [local instance] diagramSimplicialEnrichment kanQuillenModelCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

section ReplacementVertex

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)

abbrev Sheaves := (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1})
abbrev Hypersheaves := (hypercompletion (Sheaves J) : SSet.{u + 1})

variable (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (d : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (F : bifibrantNerve M ⟶ Hypersheaves J)

include hMcof in
theorem replacementBifibrant (U : (Cᵒᵖ ⥤ SSet.{u})) : BifibrantFor M ((letI := M; fibrantReplacement d).obj U) :=
  ⟨isCofibrant_injective M hMcof _, letI := M; fibrantReplacement_isFibrant d U⟩

/-- The hypercomplete image of the displayed original presheaf by the fixed comparison. -/
def hypercompleteVertex (U : (Cᵒᵖ ⥤ SSet.{u})) : (Hypersheaves J) _⦋0⦌ :=
  F.app (op ⦋0⦌) (strictBifibrantVertex M ((letI := M; fibrantReplacement d).obj U) (replacementBifibrant M hMcof d U))

end ReplacementVertex

section ConstantChart

open scoped SimplicialSelfEnrichment

variable {C : Type u} [SmallCategory C]

private theorem pointwiseKanPresheaf_const (K : KanCat.{u}) :
    pointwiseKanPresheaf ((Functor.const Cᵒᵖ).obj K.obj) (fun _ ↦ K.property) =
        presheaves.const (nerve C) K := by
  let P := (Functor.const Cᵒᵖ).obj K.obj
  let D := (pointwiseKanDiagram P (fun _ ↦ K.property)).to
  let v := simplicialNerveVertex (pointwiseKanDiagram P (fun _ ↦ K.property))
  let Y := enrichedNerve (bifibrantObjects (⊤ : ObjectProperty SSet.{u})).FullSubcategory
  let k : (bifibrantObjects (⊤ : ObjectProperty SSet.{u})).FullSubcategory :=
    ⟨K.obj, (congrFun bifibrantObjects_top_eq _).mpr K.property⟩
  let k₀ : Y _⦋0⦌ := (simplicialNerveVertexEquiv _).symm (ForgetEnrichment.of SSet.{u} k)
  have hK : kanBifibrantNerveIso.hom.app (op ⦋0⦌) k₀ = spaces.ofKan K := by
    apply spaces.vertexEquiv.injective
    apply ObjectProperty.FullSubcategory.ext
    rw [kanBifibrantNerveIso_hom_obj]
    rfl
  have hc : (functionSpaceVertexEquiv _ Y).symm
      ((objectwiseRestriction C).app (op ⦋0⦌) v) = SSet.const k₀ := by
    apply SSet.hom_ext
    intro m
    apply ConcreteCategory.hom_ext
    intro τ
    rw [vertexEquiv_objectwiseRestriction_app]
    let α := ((enrichedNerve (objectwiseKan C).FullSubcategory).map
      (SimplexCategory.const m.unop ⦋0⦌ 0).op v)
    let β := (nerveToDiscreteSimplicialNerve Cᵒᵖ).app m τ.down
    change evaluate (presheafIndex C) (objectwiseKan C) (bifibrantObjects ⊤)
      (fun F X ↦ F.property X) α β = Y.map (SimplexCategory.const m.unop ⦋0⦌ 0).op k₀
    refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun i j ↦ ?_
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro f
    simp only [eqToHom_refl, Category.comp_id]
    refine (evaluate_map_app (presheafIndex C) (objectwiseKan C) (bifibrantObjects ⊤)
      (fun F X ↦ F.property X) α β i j n f).trans ?_
    have αid : (α.map i j).app n f = StrictSimplicialDiagrams.idAt n D := by
      change ((SimplicialThickening.functor _).map i j ≫
        CartesianMonoidalCategory.toUnit _ ≫ eHomEquiv SSet.{u} (𝟙 (ForgetEnrichment.of SSet.{u} D))
          ≫ 𝟙 _).app n f = _
      simp only [Category.comp_id, CartesianMonoidalCategory.comp_toUnit_assoc,
        eHomEquiv_id]
      rfl
    rw [αid]
    have hproj (x : presheafIndex C) :
        (diagramEnrichedHomProjection D.obj.toEnrichedFunctor D.obj.toEnrichedFunctor x).app n
          (StrictSimplicialDiagrams.idAt n D) = StrictSimplicialDiagrams.idAt n K.obj := by
      have h := diagram_eHomEquiv_π (𝟙 D.obj) x
      rw [component_id, eHomEquiv_id, eHomEquiv_id] at h
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h n) PUnit.unit
    change compAt ((diagramEnrichedHomProjection D.obj.toEnrichedFunctor D.obj.toEnrichedFunctor
      (β.obj i)).app n (StrictSimplicialDiagrams.idAt n D))
      (((presheafObj C P).map (β.obj i) (β.obj j)).app n ((β.map i j).app n f)) = _
    have hp := hproj (β.obj i)
    rw [hp]
    refine (idAt_comp' (B := SSet.{u})
      (((presheafObj C P).map (β.obj i) (β.obj j)).app n ((β.map i j).app n f))).trans ?_
    rfl
  apply (presheaves.vertexEquiv _).injective
  rw [presheaves.vertexEquiv_const]
  change (functionSpaceVertexEquiv _ _).symm
    ((projectivePresheafTargetIso C).hom.app (op ⦋0⦌)
      ((objectwiseRestriction C).app (op ⦋0⦌) v)) = _
  have htransport := vertexEquiv_functorSimplicialSetIso
    (SSet.uliftFunctor.{u + 1, u}.mapIso (nerveOpIso C)) kanBifibrantNerveIso
    ((objectwiseRestriction C).app (op ⦋0⦌) v)
  refine htransport.trans ?_
  rw [hc, SSet.const_comp, SSet.comp_const, hK]

end ConstantChart

section NamedReflection

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
  (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
  (dI : letI := I; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (a : presheaves (nerve C) ⟶ Sheaves J) (L : Sheaves J ⟶ Hypersheaves J)

/-- The image of an original presheaf through global injective replacement and the named
reflectors on presheaves and sheaves. -/
private def namedHypercompleteVertex (U : Cᵒᵖ ⥤ SSet.{u}) : (Hypersheaves J) _⦋0⦌ :=
  (injectivePresheafComparison C I hIcof hIw ≫ a ≫ L).app (op ⦋0⦌)
    (strictBifibrantVertex I ((letI := I; fibrantReplacement dI).obj U)
      (replacementBifibrant I hIcof dI U))

/-- The named endpoint of the representable is the two named reflections of the
printed Yoneda vertex of the original site object. -/
private theorem namedRepresentableEndpoint (X : C) :
    Nonempty (HomotopyCategory.mk ((a ≫ L).app (op ⦋0⦌) (printedYonedaVertex (nerveObj X))) ≅
      HomotopyCategory.mk (namedHypercompleteVertex J I hIcof hIw dI a L (representableSSet X))) := by
  let := I
  let θ := injectivePresheafComparison C I hIcof hIw
  let η := (fibrantReplacementUnit dI).app (representableSSet X)
  let h₀ : BifibrantFor I (representableSSet X) :=
    bifibrantFor_constantSimplicialPresheaf I hIcof hIw (yoneda.obj X)
  let h₁ := replacementBifibrant I hIcof dI (representableSSet X)
  obtain ⟨e, he, -⟩ := exists_iso_printedYonedaVertex_representable I hIcof hIw X
  have hη : diagramWeakEquivalences Cᵒᵖ SSet.{u} η := by
    rw [← hIw, ← weakEquivalence_iff]
    exact fibrantReplacementUnit_weakEquivalence dI (representableSSet X)
  have hinv := isEquivalenceEdge_strictBifibrantArrow_comp_theta I hIcof hIw h₀ h₁ hη
  let b := (strictBifibrantEdge I h₀ h₁ η).map θ
  have : IsIso (HomotopyCategory.homMk b) :=
    isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (strictBifibrantArrow I h₀ h₁ η ≫ θ)))
      b (SSet.yonedaEquiv_comp _ _) hinv
  exact ⟨(mapHomotopyCategory (a ≫ L)).mapIso
    (asIso (HomotopyCategory.homMk e) ≪≫ asIso (HomotopyCategory.homMk b))⟩

/-- At a terminal site object, the original augmentation has the final hypercomplete
object as its target, up to the named endpoint identification. -/
private theorem namedRepresentableEndpoint_isFinal {X : C} (hX : IsTerminal X)
    (ha : IsLeftExact a) (hL : IsLeftExact L) :
    IsFinal (Hypersheaves J) (namedHypercompleteVertex J I hIcof hIw dI a L (representableSSet X)) := by
  let : (Sheaves J).Quasicategory := fullSubcategory_quasicategory _
  let : (Hypersheaves J).Quasicategory := fullSubcategory_quasicategory _
  have hn : IsFinal (nerve C) (nerveObj X) :=
    (isFinal_nerve_iff_nonempty_isTerminal X).2 ⟨hX⟩
  exact isFinal_of_nonempty_iso (hL.isFinal_image (ha.isFinal_image (isFinal_printedYonedaVertex hn)))
    (namedRepresentableEndpoint J I hIcof hIw dI a L X)

/-- The strict constant simplicial presheaf and the Book's constant presheaf of spaces
give the same coefficient after the chosen sheafification and hypercompletion. -/
private theorem namedConstantEndpoint (K : KanCat.{u}) :
    Nonempty (HomotopyCategory.mk ((a ≫ L).app (op ⦋0⦌) (presheaves.const (nerve C) K)) ≅
      HomotopyCategory.mk (namedHypercompleteVertex J I hIcof hIw dI a L
        ((Functor.const Cᵒᵖ).obj K.obj))) := by
  let := I
  let P := (Functor.const Cᵒᵖ).obj K.obj
  let RP := (fibrantReplacement dI).obj P
  let η := (fibrantReplacementUnit dI).app P
  have hRP := replacementBifibrant I hIcof dI P
  have hkan : ∀ X, (RP.obj X).KanComplex :=
    fun X ↦ pointwise_kanComplex_of_bifibrantFor I hIcof hIw hRP X
  have hη : diagramWeakEquivalences Cᵒᵖ SSet.{u} η := by
    rw [← hIw, ← weakEquivalence_iff]
    exact fibrantReplacementUnit_weakEquivalence dI P
  obtain ⟨e⟩ := pointwiseKanPresheaf_iso_of_weakEquivalence (fun _ ↦ K.property) hkan η hη
  have hP := pointwiseKanPresheaf_const (C := C) K
  have hRP' := injectiveVertex_eq_pointwiseKanPresheaf I hIcof hIw RP hRP hkan
  let F := (a ≫ L).app (op ⦋0⦌)
  refine ⟨?_⟩
  exact eqToIso (congrArg (fun x ↦ HomotopyCategory.mk (F x)) hP.symm) ≪≫
    (mapHomotopyCategory (a ≫ L)).mapIso e ≪≫
    eqToIso (congrArg (fun x ↦ HomotopyCategory.mk (F x)) hRP'.symm)

/-- At the final site object the coefficient on the strict constant is the inverse image
of the original Kan test space for the displayed global-sections morphism. -/
private theorem namedConstantEndpoint_iso_inverseImage {X : C} (hX : IsTerminal X)
    (ha : IsQuasicategoryLeftAdjoint a (SiteSheaves.sheavesOnSite (nerveTopology J)).ι)
    (hL : IsQuasicategoryLeftAdjoint L (hypercompletion (Sheaves J)).ι)
    (haLex : IsLeftExact a) (hLLex : IsLeftExact L) (K : KanCat.{u}) :
    Nonempty (HomotopyCategory.mk
        ((namedGlobalSections J hX a L ha hL haLex hLLex).inverseImage.app (op ⦋0⦌) (spaces.ofKan K)) ≅
      HomotopyCategory.mk (namedHypercompleteVertex J I hIcof hIw dI a L
        ((Functor.const Cᵒᵖ).obj K.obj))) := by
  rw [namedGlobalSections_inverseImage]
  exact namedConstantEndpoint J I hIcof hIw dI a L K


end NamedReflection

end

end HigherToposTheory.StrictHypercoverMapping

namespace HigherToposTheory.HoyoisLocalizedComparison

open LocalModelStructure StrictHypercoverMapping HypercompletePresentation HypercoverFiniteRefinement

universe u

attribute [local instance] diagramSimplicialEnrichment kanQuillenModelCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) (X : C)
  (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
  (dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (F : bifibrantNerve M ⟶ Hypersheaves J) (heF : SSet.categoricalEquivalences F)

include hMw heF in
/-- The constant augmentation value in the coherent comparison presents the actual
Book right mapping space between the two original localized vertices. -/
theorem augmentationValue_iso_nativeMapping (K : KanCat.{u}) :
    Nonempty (toKanHomotopyCategory.obj (SSet.uliftFunctor.{u + 1, u}.obj
      (augmentationValue (localCoefficient M dM K.obj) X).obj) ≅
      toKanHomotopyCategory.obj (rightMappingSpace
        (hypercompleteVertex J M hMcof dM F (representableSSet X))
        (hypercompleteVertex J M hMcof dM F (constantCoefficient K.obj)))) := by
  let := M
  let T := SSet.uliftFunctor.{u + 1, u}
  let Q := toKanHomotopyCategory.{u + 1}
  let y := representableSSet X
  let P := constantCoefficient (C := C) K.obj
  let G := localCoefficient M dM K.obj
  let R := (fibrantReplacement dM).obj y
  let e := (fibrantReplacementUnit dM).app y
  have he : IsLocalEquivalence J e := by
    have h := (weakEquivalence_iff _).1 (fibrantReplacementUnit_weakEquivalence dM y)
    rwa [hMw] at h
  have hG : IsFibrant G := fibrantReplacement_isFibrant dM P
  obtain ⟨_, hR, hPre⟩ := mappingPrecomp_of_localEquivalence J M hMcof hMw hG he
  let B := simplicialPresheafMappingSpace y G
  let A := simplicialPresheafMappingSpace R G
  let k := simplicialPresheafMappingPrecomp G e
  have iK : IsIso (Q.map (T.map k)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      ((simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _).2 hPre)
  have iUnit : IsIso (Q.map (T.map (exInfinityUnit.app B))) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      ((simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _).2
        (simplicialGeometricWeakEquivalences_of_anodyneExtensions (anodyneExtensions_exInfinityUnit _)))
  let D := ForgetEnrichment SSet.{u} (BifibrantSubcategory M)
  let r : D := ForgetEnrichment.of SSet.{u} ⟨R, replacementBifibrant M hMcof dM y⟩
  let g : D := ForgetEnrichment.of SSet.{u} ⟨G, replacementBifibrant M hMcof dM P⟩
  let r₀ := (simplicialNerveVertexEquiv D).symm r
  let g₀ := (simplicialNerveVertexEquiv D).symm g
  let cmp := simplicialNerveRightMappingULiftIso.{u, u + 1} D r g
  let m := (projectionMate coherentRightMappingAdjunction coherentRightMappingProjection).app (T.obj A)
  let : A.KanComplex := hR
  let : (T.obj A).KanComplex := inferInstanceAs ((SSet.uliftFunctor.{u + 1, u}).obj A).KanComplex
  have im : IsIso (Q.map m) :=
    isIso_map_projectionMate coherentRightMappingAdjunction coherentRightMappingProjection
      isIso_map_coherentRightMappingProjection (T.obj A)
  let : (bifibrantNerve M).Quasicategory := bifibrantNerve_localModel_quasicategory J M hMcof hMw
  let : (Sheaves J).Quasicategory := fullSubcategory_quasicategory _
  let : (Hypersheaves J).Quasicategory := fullSubcategory_quasicategory _
  have iF : IsIso (Q.map (rightMappingSpaceMap F r₀ g₀)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (geometric_rightMap_of_categorical F heF r₀ g₀)
  change Nonempty (Q.obj (T.obj (exInfinity.obj B)) ≅ _)
  exact ⟨(asIso (Q.map (T.map (exInfinityUnit.app B)))).symm ≪≫
    (asIso (Q.map (T.map k))).symm ≪≫ asIso (Q.map m) ≪≫ Q.mapIso cmp.symm ≪≫
    asIso (Q.map (rightMappingSpaceMap F r₀ g₀))⟩

section

variable (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
  (dI : letI := I; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (hF : F ≫ (hypercompletion (Sheaves J)).ι ≫ (SiteSheaves.sheavesOnSite (nerveTopology J)).ι =
    bifibrantNerveInclusion J M I hMcof hMw hIcof hIw ≫ injectivePresheafComparison C I hIcof hIw)
  (a : presheaves (nerve C) ⟶ Sheaves J) (L : Sheaves J ⟶ Hypersheaves J)
  (ha : IsQuasicategoryLeftAdjoint a (SiteSheaves.sheavesOnSite (nerveTopology J)).ι)
  (hL : IsQuasicategoryLeftAdjoint L (hypercompletion (Sheaves J)).ι)

include hMw hF ha hL in
private theorem originalLocalizationVertexIso (P : Cᵒᵖ ⥤ SSet.{u}) :
    Nonempty (HomotopyCategory.mk (namedHypercompleteVertex J I hIcof hIw dI a L P) ≅
      HomotopyCategory.mk (hypercompleteVertex J M hMcof dM F P)) := by
  let : (Sheaves J).Quasicategory := fullSubcategory_quasicategory _
  let : (Hypersheaves J).Quasicategory := fullSubcategory_quasicategory _
  let RM := (letI := M; fibrantReplacement dM)
  let RI := (letI := I; fibrantReplacement dI)
  let ηM := (letI := M; fibrantReplacementUnit dM)
  let ηI := (letI := I; fibrantReplacementUnit dI)
  let θ := injectivePresheafComparison C I hIcof hIw
  let K := θ ≫ a ≫ L
  let inc := bifibrantNerveInclusion J M I hMcof hMw hIcof hIw
  let iH := (hypercompletion (Sheaves J)).ι
  let iS := (SiteSheaves.sheavesOnSite (nerveTopology J)).ι
  let R := RM.obj P
  let hM := replacementBifibrant M hMcof dM P
  let hR := bifibrantFor_injective_of_local J M I hMcof hMw hIcof hIw hM
  let hP' := replacementBifibrant I hIcof dI P
  let hR' := replacementBifibrant I hIcof dI R
  have hηI (U : Cᵒᵖ ⥤ SSet.{u}) : IsLocalEquivalence J (ηI.app U) := by
    apply diagramWeakEquivalences_le_localEquivalences J
    let := I
    have h := (weakEquivalence_iff _).1 (fibrantReplacementUnit_weakEquivalence dI U)
    rwa [hIw] at h
  have hηM : IsLocalEquivalence J (ηM.app P) := by
    let := M
    have h := (weakEquivalence_iff _).1 (fibrantReplacementUnit_weakEquivalence dM P)
    rwa [hMw] at h
  have hMap : IsLocalEquivalence J (RI.map (ηM.app P)) := by
    let := M
    have : WeakEquivalence (ηI.app P) := (weakEquivalence_iff _).2 (hMw.symm ▸ hηI P)
    have : WeakEquivalence (ηI.app R) := (weakEquivalence_iff _).2 (hMw.symm ▸ hηI R)
    have : WeakEquivalence (ηM.app P) := (weakEquivalence_iff _).2 (hMw.symm ▸ hηM)
    have hh : ηI.app P ≫ RI.map (ηM.app P) = ηM.app P ≫ ηI.app R :=
      (ηI.naturality (ηM.app P)).symm
    have hh' := (weakEquivalence_iff _).1 (weakEquivalence_of_precomp_of_fac hh)
    rwa [hMw] at hh'
  have edgeIso {U V : Cᵒᵖ ⥤ SSet.{u}} (hU : BifibrantFor I U) (hV : BifibrantFor I V)
      {k : U ⟶ V} (hk : IsLocalEquivalence J k) :
      IsIso (homMk ((strictBifibrantEdge I hU hV k).map K)) := by
    let t := strictBifibrantArrow I hU hV k
    have ht : t ∈ localEquivalenceEdges J I := by
      change IsLocalEquivalence J (edgePresheafMap I t)
      rwa [show edgePresheafMap I t = k from edgePresheafMap_strictBifibrantArrow I hU hV k]
    have he := HypercoverFiniteRefinement.isEquivalenceEdge_of_localEquivalenceEdge
      J M I hMcof hMw hIcof hIw ha hL t ht
    have htK : IsEquivalenceEdge (t ≫ K) := by
      simpa only [K, Category.assoc] using he
    exact isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (t ≫ K))) _
      (SSet.yonedaEquiv_comp _ _) htK
  let f := homMk ((strictBifibrantEdge I hP' hR' (RI.map (ηM.app P))).map K)
  let g := homMk ((strictBifibrantEdge I hR hR' (ηI.app R)).map K)
  have : IsIso f := edgeIso hP' hR' hMap
  have : IsIso g := edgeIso hR hR' (hηI R)
  let v := strictBifibrantVertex M R hM
  let vI := strictBifibrantVertex I R hR
  let z := hypercompleteVertex J M hMcof dM F P
  have hInc : inc.app (op ⦋0⦌) v = vI := by
    have hs := congrArg edgeSource
      (strictBifibrantArrow_inclusion J M I hMcof hMw hIcof hIw hM hM (𝟙 R))
    change inc.app (op ⦋0⦌) (edgeSource (strictBifibrantArrow M hM hM (𝟙 R))) =
      edgeSource (strictBifibrantArrow I hR hR (𝟙 R)) at hs
    rw [strictBifibrantArrow_source, strictBifibrantArrow_source] at hs
    exact hs
  have hZ : ((iH ≫ iS).app (op ⦋0⦌) z) = θ.app (op ⦋0⦌) vI := by
    have h := congrArg (fun k => k.app (op ⦋0⦌) v) hF
    change (iH ≫ iS).app (op ⦋0⦌) z = θ.app (op ⦋0⦌) (inc.app (op ⦋0⦌) v) at h
    exact h.trans (congrArg (θ.app (op ⦋0⦌)) hInc)
  obtain ⟨adjS⟩ := ha.nonempty_adjunction
  obtain ⟨adjH⟩ := hL.nonempty_adjunction
  have hFFiS : SimplicialMap.IsFullyFaithful iS := isFullyFaithful_fullSubcategory_ι _
  have := hFFiS.ordinary.some.full
  have := hFFiS.ordinary.some.faithful
  have : IsIso adjS.counit := Adjunction.counit_isIso_of_R_fully_faithful adjS
  have hFFiH : SimplicialMap.IsFullyFaithful iH := isFullyFaithful_fullSubcategory_ι _
  have := hFFiH.ordinary.some.full
  have := hFFiH.ordinary.some.faithful
  have : IsIso adjH.counit := Adjunction.counit_isIso_of_R_fully_faithful adjH
  let S := (mapHomotopyCategory L).mapIso (asIso (adjS.counit.app (HomotopyCategory.mk (iH.app (op ⦋0⦌) z))))
  let H := asIso (adjH.counit.app (HomotopyCategory.mk z))
  exact ⟨asIso f ≪≫ (asIso g).symm ≪≫
    eqToIso (congrArg (fun w => HomotopyCategory.mk ((a ≫ L).app (op ⦋0⦌) w)) hZ.symm) ≪≫ S ≪≫ H⟩

include dI hMw hF heF in
/-- At a final base, the target value is the Book mapping space from the final hypersheaf
to the inverse image of the given Kan coefficient. -/
theorem augmentationValue_iso_globalSections (hX : IsTerminal X)
    (haLex : IsLeftExact a) (hLLex : IsLeftExact L) (K : KanCat.{u}) :
    let π := namedGlobalSections J hX a L ha hL haLex hLLex
    let x := hypercompleteVertex J M hMcof dM F (representableSSet X)
    let z := π.inverseImage.app (op ⦋0⦌) (spaces.ofKan K)
    IsFinal (Hypersheaves J) x ∧
      Nonempty (toKanHomotopyCategory.obj (SSet.uliftFunctor.{u + 1, u}.obj
        (augmentationValue (localCoefficient M dM K.obj) X).obj) ≅
        toKanHomotopyCategory.obj (rightMappingSpace x z)) := by
  dsimp only
  let : (Sheaves J).Quasicategory := fullSubcategory_quasicategory _
  let : (Hypersheaves J).Quasicategory := fullSubcategory_quasicategory _
  have hx := namedRepresentableEndpoint_isFinal J I hIcof hIw dI a L hX haLex hLLex
  have ex := originalLocalizationVertexIso J M hMcof hMw dM F I hIcof hIw dI hF
    a L ha hL (representableSSet X)
  obtain ⟨eK⟩ := namedConstantEndpoint_iso_inverseImage J I hIcof hIw dI a L hX ha hL haLex hLLex K
  obtain ⟨eG⟩ := originalLocalizationVertexIso J M hMcof hMw dM F I hIcof hIw dI hF
    a L ha hL (constantCoefficient (C := C) K.obj)
  obtain ⟨em⟩ := augmentationValue_iso_nativeMapping J X M hMcof hMw dM F heF K
  obtain ⟨et⟩ := kanIso_rightMappingSpace_of_iso
    (hypercompleteVertex J M hMcof dM F (representableSSet X)) (eK ≪≫ eG).symm
  exact ⟨isFinal_of_nonempty_iso hx ex, ⟨em ≪≫ et⟩⟩

end

end

section LiftedEndpoint

private noncomputable def liftedSpaceValueIso (A : KanCat.{u}) :
    let x := spacesValueUniverseLift.{u}.app (op ⦋0⦌) (ULift.up (spaces.ofKan A))
    (spaces.vertexEquiv x).obj ≅ (SSet.uliftFunctor.{u + 1, u}).obj A.obj := by
  let e := simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}
  let x := e.inv.app (op ⦋0⦌) (spaces.ofKan A)
  have hx : coherentNerveVertexEquiv (simplicialEnrichmentULift.{u, u + 1} KanCat.{u}) x = A := by
    rw [← simplicialNerveEnrichmentULiftIso_vertex KanCat.{u} x]
    change spaces.vertexEquiv (e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) _)) = _
    rw [Iso.inv_hom_id_app_apply, spaces.vertexEquiv_ofKan]
  change (kanValueUniverseLift.obj (x.obj ⟨⟨0⟩⟩)).obj ≅ _
  rw [← coherentNerveVertexEquiv_eval x, hx]
  exact (ObjectProperty.ι _).mapIso (liftKanObjIso A).symm

private theorem edge_transport_source {X : SSet.{u}} {x x' y : X _⦋0⦌} (h : x = x') (e : Edge x y) :
    (show Edge x' y from h ▸ e).edge = e.edge := by
  cases h
  rfl

section

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (M I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
  (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
  (dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (dI : letI := I; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (F : bifibrantNerve M ⟶ Hypersheaves J)
  (hF : F ≫ (hypercompletion (Sheaves J)).ι ≫ (SiteSheaves.sheavesOnSite (nerveTopology J)).ι =
    bifibrantNerveInclusion J M I hMcof hMw hIcof hIw ≫ injectivePresheafComparison C I hIcof hIw)
  (heF : SSet.categoricalEquivalences F)
  (a : presheaves (nerve C) ⟶ Sheaves J) (L : Sheaves J ⟶ Hypersheaves J)
  (ha : IsQuasicategoryLeftAdjoint a (SiteSheaves.sheavesOnSite (nerveTopology J)).ι)
  (hL : IsQuasicategoryLeftAdjoint L (hypercompletion (Sheaves J)).ι)

/-- The universe-lifted augmentation value used by the native comparison. -/
noncomputable abbrev liftedAugmentationValue {X : C} (K : KanCat.{u}) : spaces.{u + 1} _⦋0⦌ :=
  spacesValueUniverseLift.{u}.app (op ⦋0⦌) (ULift.up (value M dM (X := X) K))

include dI hF heF in
/-- The actual local augmentation value maps by an equivalence to the native
global-sections mapping space. -/
theorem exists_globalSectionsEndpoint (hX : IsTerminal X)
    (haLex : IsLeftExact a) (hLLex : IsLeftExact L) (K : KanCat.{u}) :
    let π := namedGlobalSections J hX a L ha hL haLex hLLex
    let x := hypercompleteVertex J M hMcof dM F (representableSSet X)
    let z := π.inverseImage.app (op ⦋0⦌) (spaces.ofKan K)
    let B := rightMappingSpace x z
    IsFinal (Hypersheaves J) x ∧
      ∃ (hB : B.KanComplex) (b : Edge (liftedAugmentationValue M dM (X := X) K) (spaces.ofKan ⟨B, hB⟩)),
        IsEquivalenceEdge (SSet.yonedaEquiv.symm b.edge) := by
  dsimp only
  let : (Sheaves J).Quasicategory := fullSubcategory_quasicategory _
  let : (Hypersheaves J).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨hx, ⟨e⟩⟩ := augmentationValue_iso_globalSections J X M hMcof hMw dM F heF
    I hIcof hIw dI hF a L ha hL hX haLex hLLex K
  let A := augmentationValue (localCoefficient M dM K.obj) X
  let y := liftedAugmentationValue M dM (X := X) K
  let B := rightMappingSpace (hypercompleteVertex J M hMcof dM F (representableSSet X))
    ((namedGlobalSections J hX a L ha hL haLex hLLex).inverseImage.app (op ⦋0⦌) (spaces.ofKan K))
  let : (spaces.vertexEquiv y).obj.KanComplex := (spaces.vertexEquiv y).property
  let hB : B.KanComplex := HigherToposTheory.rightMappingSpace_kanComplex _ _
  let : B.KanComplex := hB
  obtain ⟨f, hf⟩ := exists_homotopyEquiv_of_toKanHomotopyCategory_iso
    (toKanHomotopyCategory.mapIso (liftedSpaceValueIso A) ≪≫ e)
  let k : spaces.vertexEquiv y ⟶ (⟨B, hB⟩ : KanCat.{u + 1}) := ObjectProperty.homMk f
  have hy : spaces.ofKan (spaces.vertexEquiv y) = y := spaces.vertexEquiv.symm_apply_apply y
  let b : Edge y (spaces.ofKan ⟨B, hB⟩) := hy ▸ spacesEdgeOfHom k
  have hb : IsEquivalenceEdge (SSet.yonedaEquiv.symm b.edge) := by
    rw [show b.edge = (spacesEdgeOfHom k).edge from edge_transport_source hy (spacesEdgeOfHom k)]
    exact (isEquivalenceEdge_spacesEdgeOfHom_iff k).2
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).2
        ((isIso_toKanHomotopyCategory_map_iff_of_kan f).2 hf))
  exact ⟨hx, hB, b, hb⟩

end

end LiftedEndpoint

end HigherToposTheory.HoyoisLocalizedComparison
