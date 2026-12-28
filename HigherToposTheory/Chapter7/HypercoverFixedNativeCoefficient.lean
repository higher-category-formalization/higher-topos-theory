module

public import HigherToposTheory.Chapter7.HypercoverFixedCospanReadback
public import HigherToposTheory.Chapter7.HypercoverGlobalSectionsEndpoint
import all HigherToposTheory.Chapter7.HypercoverGlobalSectionsEndpoint
import all HigherToposTheory.Chapter7.HypercoverReflectorFinality
import all HigherToposTheory.Chapter7.HypercoverShapeCoefficients
import all HigherToposTheory.Chapter7.CompletedHypercoverColimit
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison
import all HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter5.LocalizationUniversalProperty

/-!
# The native coefficient square on the original bounded split index

The two named reflectors send the literal strict coefficient unit to the same
class as the original intrinsic unit, after the comparison in the presheaf chart.
This is the native side of the fixed readback for Hoyois, Proposition 5.1 and (5.2).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality LocalModelStructure StrictHypercoverMapping HypercompletePresentation
open HoyoisLocalizedComparison SliceClassification

noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [local instance] diagramSimplicialEnrichment kanQuillenModelCategory

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
  (M I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
  (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
  (dM : letI := M; MorphismProperty.FunctorialFactorizationData
    (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (dI : letI := I; MorphismProperty.FunctorialFactorizationData
    (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))

abbrev injectiveFixedTest (K : KanCat.{u}) :=
  (letI := I; fibrantReplacement dI).obj (constantCoefficient (C := C) K.obj)

abbrev fixedInjectiveUnit (K : KanCat.{u}) :=
  (letI := I; fibrantReplacementUnit dI).app (constantCoefficient (C := C) K.obj)

include J hMcof hMw hIcof hIw in
private theorem strictLocalTest_bifibrant (K : KanCat.{u}) :
    BifibrantFor I (localCoefficient M dM K.obj) :=
  bifibrantFor_injective_of_local J M I hMcof hMw hIcof hIw
    (replacementBifibrant M hMcof dM (constantCoefficient (C := C) K.obj))

include J hMcof hMw hIcof hIw in
/-- A map out of the ordinary injective replacement represents the literal local
replacement unit, by an equality before passing to any homotopy category. -/
theorem exists_fixedReplacementUnitFactor (K : KanCat.{u}) :
    ∃ f : injectiveFixedTest I dI K ⟶ localCoefficient M dM K.obj,
      fixedInjectiveUnit I dI K ≫ f = coefficientUnit M dM K.obj := by
  let := I
  have : IsFibrant (localCoefficient M dM K.obj) :=
    (strictLocalTest_bifibrant J M I hMcof hMw hIcof hIw dM K).2
  have : Cofibration (fixedInjectiveUnit I dI K) :=
    (cofibration_iff _).2 (dI.hi (toTerminalArrow.obj (constantCoefficient (C := C) K.obj))).1
  have : WeakEquivalence (fixedInjectiveUnit I dI K) :=
    fibrantReplacementUnit_weakEquivalence dI _
  let sq : CommSq (coefficientUnit M dM K.obj) (fixedInjectiveUnit I dI K)
      (terminal.from (localCoefficient M dM K.obj)) (terminal.from (injectiveFixedTest I dI K)) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  have hLift : HasLiftingProperty (fixedInjectiveUnit I dI K)
      (terminal.from (localCoefficient M dM K.obj)) := inferInstance
  obtain ⟨f⟩ := (hLift.sq_hasLift sq).exists_lift
  exact ⟨f.l, f.fac_left⟩

include hMw hIw in
private theorem fixedReplacementUnitFactor_local (K : KanCat.{u})
    (f : injectiveFixedTest I dI K ⟶ localCoefficient M dM K.obj)
    (hf : fixedInjectiveUnit I dI K ≫ f = coefficientUnit M dM K.obj) :
    IsLocalEquivalence J f := by
  have hweak : diagramWeakEquivalences Cᵒᵖ SSet.{u} (fixedInjectiveUnit I dI K) := by
    let := I
    have h := (weakEquivalence_iff _).1 (fibrantReplacementUnit_weakEquivalence dI (constantCoefficient (C := C) K.obj))
    rwa [hIw] at h
  let := M
  have : WeakEquivalence (fixedInjectiveUnit I dI K) := by
    rw [weakEquivalence_iff, hMw]
    exact diagramWeakEquivalences_le_localEquivalences J _ hweak
  have : WeakEquivalence (coefficientUnit M dM K.obj) :=
    fibrantReplacementUnit_weakEquivalence dM _
  have h := (weakEquivalence_iff _).1 (weakEquivalence_of_precomp_of_fac hf)
  rwa [hMw] at h

private abbrev injectiveTestBifibrant (K : KanCat.{u}) :=
  replacementBifibrant I hIcof dI (constantCoefficient (C := C) K.obj)

private abbrev strictTestVertex (K : KanCat.{u}) :=
  (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌)
    (strictBifibrantVertex I (injectiveFixedTest I dI K) (injectiveTestBifibrant I hIcof dI K))

private theorem constantToStrictTest (K : KanCat.{u}) :
    Nonempty (HomotopyCategory.mk ((testPresheaf C).app (op ⦋0⦌) (spaces.ofKan K)) ≅
      HomotopyCategory.mk (strictTestVertex I hIcof hIw dI K)) := by
  let hQ := pointwise_kanComplex_of_bifibrantFor I hIcof hIw (injectiveTestBifibrant I hIcof dI K)
  have hw : diagramWeakEquivalences Cᵒᵖ SSet.{u} (fixedInjectiveUnit I dI K) := by
    let := I
    have h := (weakEquivalence_iff _).1 (fibrantReplacementUnit_weakEquivalence dI (constantCoefficient (C := C) K.obj))
    rwa [hIw] at h
  have h := HypercoverFiniteRefinement.pointwiseKanPresheaf_iso_of_weakEquivalence
    (fun _ ↦ K.property) hQ (fixedInjectiveUnit I dI K) hw
  have hconst : (testPresheaf C).app (op ⦋0⦌) (spaces.ofKan K) = presheaves.const (nerve C) K := rfl
  rw [hconst]
  dsimp only [Functor.id_obj, constantCoefficient] at h
  rw [pointwiseKanPresheaf_const K] at h
  unfold strictTestVertex
  rw [HypercoverFiniteRefinement.injectiveVertex_eq_pointwiseKanPresheaf I hIcof hIw _ _ hQ]
  exact h

variable (a : presheaves (nerve C) ⟶ Sheaves J) (L : Sheaves J ⟶ Hypersheaves J)
  (ha : IsQuasicategoryLeftAdjoint a (SiteSheaves.sheavesOnSite (nerveTopology J)).ι)
  (hL : IsQuasicategoryLeftAdjoint L (hypercompletion (Sheaves J)).ι)

def fixedReplacementEdge (K : KanCat.{u})
    (f : injectiveFixedTest I dI K ⟶ localCoefficient M dM K.obj) :
    (Δ[1] : SSet.{u + 1}) ⟶ presheaves (nerve C) :=
  strictBifibrantArrow I (injectiveTestBifibrant I hIcof dI K)
    (strictLocalTest_bifibrant J M I hMcof hMw hIcof hIw dM K) f ≫
      injectivePresheafComparison C I hIcof hIw

private theorem presheafLocalizationUnit_isUnit :
    (presheafLocalizationUnit J a L ha hL).IsUnit := by
  let : (Sheaves J).Quasicategory := fullSubcategory_quasicategory _
  let : (Hypersheaves J).Quasicategory := fullSubcategory_quasicategory _
  exact ((isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).mp
    (isQuasicategoryLeftAdjoint_comp _ _ _ _ ha hL)).choose_spec

variable (F : bifibrantNerve M ⟶ Hypersheaves J)
  (hF : F ≫ ((hypercompletion (Sheaves J)).ι ≫ (SiteSheaves.sheavesOnSite (nerveTopology J)).ι) =
    bifibrantNerveInclusion J M I hMcof hMw hIcof hIw ≫ injectivePresheafComparison C I hIcof hIw)

include hF in
/-- In presheaves, the actual unit of the two reflectors is isomorphic as an arrow
to the original strict replacement unit represented through injective replacement
of the source. The representative factors the literal unit before localization. -/
theorem exists_fixedReplacementPresheafUnitSquare (K : KanCat.{u}) :
    ∃ (f : injectiveFixedTest I dI K ⟶ localCoefficient M dM K.obj),
      fixedInjectiveUnit I dI K ≫ f = coefficientUnit M dM K.obj ∧
      let η := presheafLocalizationUnit J a L ha hL
      let x := (testPresheaf C).app (op ⦋0⦌) (spaces.ofKan K)
      let e := vertexEdge (fixedReplacementEdge J M I hMcof hMw hIcof hIw dM dI K f)
      ∃ (sourceIso : HomotopyCategory.mk x ≅ HomotopyCategory.mk (edgeSource
            (fixedReplacementEdge J M I hMcof hMw hIcof hIw dM dI K f)))
        (targetIso : HomotopyCategory.mk (((a ≫ L) ≫ ((hypercompletion (Sheaves J)).ι ≫ (SiteSheaves.sheavesOnSite (nerveTopology J)).ι)).app (op ⦋0⦌) x) ≅
          HomotopyCategory.mk (edgeTarget (fixedReplacementEdge J M I hMcof hMw hIcof hIw dM dI K f))),
        homMk (η.component x) ≫ targetIso.hom = sourceIso.hom ≫ homMk e := by
  let : (Sheaves J).Quasicategory := fullSubcategory_quasicategory _
  let : (Hypersheaves J).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨f, hf⟩ := exists_fixedReplacementUnitFactor J M I hMcof hMw hIcof hIw dM dI K
  refine ⟨f, hf, ?_⟩
  dsimp only
  let hB := strictLocalTest_bifibrant J M I hMcof hMw hIcof hIw dM K
  let s := strictBifibrantArrow I (injectiveTestBifibrant I hIcof dI K) hB f
  let θ := injectivePresheafComparison C I hIcof hIw
  let e := vertexEdge (s ≫ θ)
  let l := a ≫ L
  let r := ((hypercompletion (Sheaves J)).ι ≫ (SiteSheaves.sheavesOnSite (nerveTopology J)).ι)
  let η := presheafLocalizationUnit J a L ha hL
  let adj := ordinaryAdjunction η (presheafLocalizationUnit_isUnit J a L ha hL)
  let x := (testPresheaf C).app (op ⦋0⦌) (spaces.ofKan K)
  have hS : edgeSource (s ≫ θ) = strictTestVertex I hIcof hIw dI K := by
    change θ.app (op ⦋0⦌) (edgeSource s) = _
    rw [show s = strictBifibrantArrow I (injectiveTestBifibrant I hIcof dI K) hB f from rfl,
      strictBifibrantArrow_source]
  obtain ⟨i⟩ := constantToStrictTest I hIcof hIw dI K
  let c := i ≪≫ eqToIso (congrArg HomotopyCategory.mk hS.symm)
  have hLocal : s ∈ localEquivalenceEdges J I := by
    change IsLocalEquivalence J (edgePresheafMap I s)
    rw [show s = strictBifibrantArrow I (injectiveTestBifibrant I hIcof dI K) hB f from rfl,
      edgePresheafMap_strictBifibrantArrow]
    exact fixedReplacementUnitFactor_local J M I hMw hIw dM dI K f hf
  have hl := HypercoverFiniteRefinement.isEquivalenceEdge_of_localEquivalenceEdge
    J M I hMcof hMw hIcof hIw ha hL s hLocal
  have he : IsIso ((mapHomotopyCategory l).map (homMk e)) := by
    rw [mapHomotopyCategory_map_homMk]
    have hh : IsEquivalenceEdge ((s ≫ θ) ≫ l) := by simpa only [θ, l, Category.assoc] using hl
    exact isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv ((s ≫ θ) ≫ l))) (e.map l)
      (SSet.yonedaEquiv_comp _ _) hh
  let y := strictBifibrantVertex M (localCoefficient M dM K.obj)
    (replacementBifibrant M hMcof dM (constantCoefficient (C := C) K.obj))
  have hY : r.app (op ⦋0⦌) (F.app (op ⦋0⦌) y) = edgeTarget (s ≫ θ) := by
    have hh := ConcreteCategory.congr_hom (NatTrans.congr_app hF (op ⦋0⦌)) y
    change r.app (op ⦋0⦌) (F.app (op ⦋0⦌) y) =
      θ.app (op ⦋0⦌) (edgeTarget s)
    rw [show s = strictBifibrantArrow I (injectiveTestBifibrant I hIcof dI K) hB f from rfl,
      strictBifibrantArrow_target]
    exact hh
  have hr : SimplicialMap.IsFullyFaithful r := fullyFaithful_comp _ _
    (isFullyFaithful_fullSubcategory_ι _) (isFullyFaithful_fullSubcategory_ι _)
  let := hr.ordinary.some.full
  let := hr.ordinary.some.faithful
  have hY' : HomotopyCategory.mk (edgeTarget (s ≫ θ)) =
      (mapHomotopyCategory r).obj (HomotopyCategory.mk (F.app (op ⦋0⦌) y)) := by
    rw [mapHomotopyCategory_obj_mk, hY]
  let : IsIso (adj.unit.app (HomotopyCategory.mk (edgeTarget (s ≫ θ)))) :=
    adj.isIso_unit_app_of_iso (X := HomotopyCategory.mk (F.app (op ⦋0⦌) y)) (eqToIso hY')
  let g := c.hom ≫ homMk e
  have : IsIso ((mapHomotopyCategory l).map g) := by
    dsimp only [g]
    rw [Functor.map_comp]
    infer_instance
  let t := asIso ((mapHomotopyCategory r).map ((mapHomotopyCategory l).map g)) ≪≫
    (asIso (adj.unit.app (HomotopyCategory.mk (edgeTarget (s ≫ θ))))).symm
  refine ⟨c, t, ?_⟩
  have hn := adj.unit.naturality g
  change g ≫ adj.unit.app (HomotopyCategory.mk (edgeTarget (s ≫ θ))) =
    adj.unit.app (HomotopyCategory.mk x) ≫
      (mapHomotopyCategory r).map ((mapHomotopyCategory l).map g) at hn
  rw [← ordinaryAdjunction_unit_app η (presheafLocalizationUnit_isUnit J a L ha hL)]
  change adj.unit.app (HomotopyCategory.mk x) ≫
      (mapHomotopyCategory r).map ((mapHomotopyCategory l).map g) ≫ _ = g
  rw [← Category.assoc, ← hn]
  simp

section IntrinsicCoefficient

variable (X : C)

/-- The named localization unit at the coherent constant presheaf of the
given Kan complex. -/
private def fixedIntrinsicCoefficientArrow (K : KanCat.{u}) :
    (Δ[1] : SSet.{u + 1}) ⟶ presheaves (nerve C) :=
  lift (SSet.const (spaces.ofKan K)) (𝟙 _) ≫ testCoefficientCylinder J a L ha hL

/-- The actual fixed cylinder is postcomposition by the single named
coefficient unit on every simplex of the opposite bounded refinement nerve. -/
private theorem intrinsicCoefficientAt_h (K : KanCat.{u}) :
    (intrinsicCoefficientAt J X a L ha hL K).h =
      smallMappingDiagram (locallySmallPresheaves C)
        (fst (BoundedMappingIndex J X) (Δ[1] : SSet.{u + 1}) ≫ boundedPresheafProjectionOp J X)
        (snd (BoundedMappingIndex J X) (Δ[1] : SSet.{u + 1}) ≫
          fixedIntrinsicCoefficientArrow J a L ha hL K) := by
  let I := BoundedMappingIndex J X
  let D := (Δ[1] : SSet.{u + 1})
  let c : I ⟶ spaces.{u} := SSet.const (spaces.ofKan K)
  change (lift (𝟙 I) c ▷ D) ≫ smallIntrinsicCoefficientCylinder J X a L ha hL = _
  rw [smallIntrinsicCoefficientCylinder, smallMappingDiagram_pre]
  apply congrArg₂ (smallMappingDiagram (locallySmallPresheaves C))
  · rw [← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst, projection,
      Category.assoc, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  · rw [← Category.assoc, ← comp_whiskerRight, CartesianMonoidalCategory.lift_snd,
      fixedIntrinsicCoefficientArrow]
    have h : c ▷ D = snd I D ≫ lift (SSet.const (spaces.ofKan K)) (𝟙 D) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [c, SSet.comp_const]
    rw [h, Category.assoc]

private theorem fixedIntrinsicCoefficientArrow_eq (K : KanCat.{u}) :
    fixedIntrinsicCoefficientArrow J a L ha hL K =
      SSet.yonedaEquiv.symm ((presheafLocalizationUnit J a L ha hL).component
        ((testPresheaf C).app (op ⦋0⦌) (spaces.ofKan K))).edge := by
  rw [AdjunctionUnitTransformation.component_yoneda, fixedIntrinsicCoefficientArrow,
    testCoefficientCylinder, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight,
    SSet.const_comp]

/-- Apply the native Hom from the same bounded projected presheaves, now
viewed as a functor in the single coefficient presheaf. -/
def boundedNativeCoefficientFunctor :
    presheaves (nerve C) ⟶ (ihom (BoundedMappingIndex J X)).obj spaces.{u} :=
  curry (smallMappingDiagram (locallySmallPresheaves C)
    (fst (BoundedMappingIndex J X) (presheaves (nerve C)) ≫ boundedPresheafProjectionOp J X)
    (snd (BoundedMappingIndex J X) (presheaves (nerve C))))

private theorem intrinsicCoefficientAt_edge (K : KanCat.{u}) :
    (natTransEdge (intrinsicCoefficientAt J X a L ha hL K)).edge =
      (((presheafLocalizationUnit J a L ha hL).component
        ((testPresheaf C).app (op ⦋0⦌) (spaces.ofKan K))).map
          (boundedNativeCoefficientFunctor J X)).edge := by
  let e := (presheafLocalizationUnit J a L ha hL).component
    ((testPresheaf C).app (op ⦋0⦌) (spaces.ofKan K))
  change SSet.yonedaEquiv (curry (intrinsicCoefficientAt J X a L ha hL K).h) =
    (boundedNativeCoefficientFunctor J X).app (op ⦋1⦌) e.edge
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply, ← SSet.yonedaEquiv_symm_comp, boundedNativeCoefficientFunctor,
    ← curry_natural_left]
  apply congrArg curry
  have hE : SSet.yonedaEquiv.symm e.edge = fixedIntrinsicCoefficientArrow J a L ha hL K :=
    (fixedIntrinsicCoefficientArrow_eq J a L ha hL K).symm
  rw [intrinsicCoefficientAt_h, smallMappingDiagram_pre, hE,
    CartesianMonoidalCategory.whiskerLeft_fst_assoc, CartesianMonoidalCategory.whiskerLeft_snd]

end IntrinsicCoefficient

variable (X : C)

include hF in
/-- On the whole bounded refinement diagram the native coefficient leg agrees
with the native Hom action of a representative of the literal replacement unit. -/
theorem exists_fixedReplacementNativeDiagramSquare (K : KanCat.{u}) :
    ∃ (f : injectiveFixedTest I dI K ⟶ localCoefficient M dM K.obj),
      fixedInjectiveUnit I dI K ≫ f = coefficientUnit M dM K.obj ∧
      let G := mapHomotopyCategory (boundedNativeCoefficientFunctor J X)
      let U := fixedReplacementEdge J M I hMcof hMw hIcof hIw dM dI K f
      ∃ (sourceIso : functorHomotopyObj (testSlice J X K ≫ smallIntrinsicSource J X) ≅
          G.obj (HomotopyCategory.mk (edgeSource U)))
        (targetIso : functorHomotopyObj (testSlice J X K ≫ smallIntrinsicLocalized J X a L) ≅
          G.obj (HomotopyCategory.mk (edgeTarget U))),
        natTransHom (intrinsicCoefficientAt J X a L ha hL K) ≫ targetIso.hom =
          sourceIso.hom ≫ G.map (homMk (vertexEdge U)) := by
  obtain ⟨f, hf, iS, iT, hI⟩ :=
    exists_fixedReplacementPresheafUnitSquare J M I hMcof hMw hIcof hIw dM dI a L ha hL F hF K
  refine ⟨f, hf, ?_⟩
  dsimp only
  let W := boundedNativeCoefficientFunctor J X
  let G := mapHomotopyCategory W
  let H := intrinsicCoefficientAt J X a L ha hL K
  let x := (testPresheaf C).app (op ⦋0⦌) (spaces.ofKan K)
  let e := (presheafLocalizationUnit J a L ha hL).component x
  let b := natTransEdge H
  have hE : b.edge = (e.map W).edge :=
    intrinsicCoefficientAt_edge J a L ha hL X K
  have hS : G.obj (HomotopyCategory.mk x) =
      functorHomotopyObj (testSlice J X K ≫ smallIntrinsicSource J X) :=
    congrArg HomotopyCategory.mk ((e.map W).src_eq.symm.trans
      ((congrArg (((ihom (BoundedMappingIndex J X)).obj spaces.{u}).δ 1) hE.symm).trans b.src_eq))
  have hT : G.obj (HomotopyCategory.mk (((a ≫ L) ≫ ((hypercompletion (Sheaves J)).ι ≫ (SiteSheaves.sheavesOnSite (nerveTopology J)).ι)).app (op ⦋0⦌) x)) =
      functorHomotopyObj (testSlice J X K ≫ smallIntrinsicLocalized J X a L) :=
    congrArg HomotopyCategory.mk ((e.map W).tgt_eq.symm.trans
      ((congrArg (((ihom (BoundedMappingIndex J X)).obj spaces.{u}).δ 0) hE.symm).trans b.tgt_eq))
  have he : eqToHom hS.symm ≫ G.map (homMk e) ≫ eqToHom hT =
      natTransHom H := by
    rw [mapHomotopyCategory_map_homMk]
    exact eqToHom_homMk_eqToHom (e.map W) b hE.symm _ _
  refine ⟨eqToIso hS.symm ≪≫ G.mapIso iS, eqToIso hT.symm ≪≫ G.mapIso iT, ?_⟩
  change natTransHom H ≫ (eqToHom hT.symm ≫ G.map iT.hom) =
    (eqToHom hS.symm ≫ G.map iS.hom) ≫ _
  rw [← he]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← G.map_comp, hI, G.map_comp]

/-- Paste the native unit square to the strict chart square at the same edge.
The two strict comparisons must be supplied together with the commuting chart equation. -/
@[expose] def fixedCoefficientReadbackOfNativeDiagramSquare (K : KanCat.{u})
    (U : (Δ[1] : SSet.{u + 1}) ⟶ presheaves (nerve C))
    (sourceNative : functorHomotopyObj (testSlice J X K ≫ smallIntrinsicSource J X) ≅
      (mapHomotopyCategory (boundedNativeCoefficientFunctor J X)).obj (HomotopyCategory.mk (edgeSource U)))
    (targetNative : functorHomotopyObj (testSlice J X K ≫ smallIntrinsicLocalized J X a L) ≅
      (mapHomotopyCategory (boundedNativeCoefficientFunctor J X)).obj (HomotopyCategory.mk (edgeTarget U)))
    (sourceStrict : (mapHomotopyCategory (boundedNativeCoefficientFunctor J X)).obj
        (HomotopyCategory.mk (edgeSource U)) ≅
      functorHomotopyObj (boundedInclusionOp J X ≫ strictDiagram K))
    (targetStrict : (mapHomotopyCategory (boundedNativeCoefficientFunctor J X)).obj
        (HomotopyCategory.mk (edgeTarget U)) ≅
      functorHomotopyObj (boundedInclusionOp J X ≫ localDiagram M dM K))
    (native_comm : natTransHom (intrinsicCoefficientAt J X a L ha hL K) ≫ targetNative.hom =
      sourceNative.hom ≫ (mapHomotopyCategory (boundedNativeCoefficientFunctor J X)).map
        (homMk (vertexEdge U)))
    (strict_comm : (mapHomotopyCategory (boundedNativeCoefficientFunctor J X)).map
        (homMk (vertexEdge U)) ≫ targetStrict.hom =
      sourceStrict.hom ≫ natTransHom (originalCoefficientAt J X M dM K)) :
    FixedCoefficientReadback J X a L ha hL M dM K where
  sourceIso := sourceNative ≪≫ sourceStrict
  targetIso := targetNative ≪≫ targetStrict
  unit_comm := by
    simp only [Iso.trans_hom, Category.assoc]
    rw [← Category.assoc, native_comm, Category.assoc, strict_comm]

end
end HigherToposTheory.HoyoisTestSpaceNaturality
