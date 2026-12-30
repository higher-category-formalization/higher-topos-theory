module

import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter3.CartesianCategoricalFibrations
import HigherToposTheory.Chapter4.FullSubcategoryComma
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.SpacesColimitExistence
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter6.ClassifyingObjectCharacterization
import HigherToposTheory.Chapter6.LocalMorphismClasses
import HigherToposTheory.Chapter6.SpacesUniversalColimits
import LeanFormalizations.Quasicategories.CartesianInverseEdges
import LeanFormalizations.Quasicategories.EquivalenceCoreInnerFibration
import Mathlib.SetTheory.Cardinal.Basic

/-!
# Examples for the classifying-object criterion (HTT Proposition 6.1.6.3)

Three concrete witnesses illustrating the necessity and scope of the hypotheses of HTT
Proposition 6.1.6.3:

1. **Positive moving example on the walking isomorphism `coherentIso.{0}`**: the non-identity
   moving arrow `walkEdge : x₀ ⟶ x₁` (with `x₀ ≠ x₁`) itself classifies `Set.univ`. Consequently,
   `arrowClassPresheaf Set.univ` preserves `0`-small limits, every slice `arrowClassSlice Set.univ b`
   (at both distinct vertices `x₀` and `x₁`) is essentially `0`-small, and the corresponding Kan
   values of `arrowClassPresheaf Set.univ` are essentially `0`-small.
2. **Necessity of Condition (2) — Lurie's motivating remark on `spaces.{u}` (printed p. 566)**:
   in `spaces.{u}` (which is presentable with universal `u`-small colimits), the class `Set.univ`
   of all morphisms is local (`LocalMorphismClasses.isLocalMorphismClass_univ_spaces`), yet the
   slice `arrowClassSlice Set.univ *` is not essentially `u`-small (via an injection from
   `Cardinal.{u}` through discrete spaces). By the forward direction of HTT Proposition 6.1.6.3
   (`IsClassifyingObject.essentiallySmall_arrowClassSlice`), `spaces.{u}` admits no object
   classifier for `Set.univ`.
3. **Necessity of Condition (1) on `spaces.{0}`**: the empty class `∅` is pullback-stable and
   every slice `arrowClassSlice ∅ z` is empty (hence essentially `0`-small), yet `∅` is not local
   (failing empty-coproduct stability) and admits no classifying object.
-/

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty MonoidalCategory MonoidalClosed
  CartesianMonoidalCategory Opposite SSet HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.Examples.ClassifyingObjectCharacterization

noncomputable section

/-! ### Example 1: Moving positive witness on the walking isomorphism -/

private abbrev walk : SSet.{0} := coherentIso.{0}

private theorem walk_kanComplex : walk.KanComplex :=
  (isFibrant_iff _).2 ((SSet.modelCategoryQuillen.fibration_iff _).2
    (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ coherentIso.rlp_terminal_from))

private abbrev walkArrows : Set ((Δ[1] : SSet.{0}) ⟶ walk) := Set.univ

private def walkEdge : (Δ[1] : SSet.{0}) ⟶ walk := SSet.yonedaEquiv.symm coherentIso.hom.edge

private theorem walkEdge_endpoints_ne :
    stdSimplex.δ (1 : Fin 2) ≫ walkEdge ≠ stdSimplex.δ (0 : Fin 2) ≫ walkEdge := by
  intro h
  have h' := congrArg SSet.yonedaEquiv h
  rw [walkEdge, stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm,
    coherentIso.hom.src_eq, coherentIso.hom.tgt_eq] at h'
  exact Bool.noConfusion (congrArg (fun x : ComposableArrows WalkingIso 0 ↦
    WalkingIso.equivBool (x.obj 0)) h')

private theorem walkArrowTarget : IsCartesianFibration (arrowEndpoint walk 1) := by
  let : walk.KanComplex := walk_kanComplex
  apply isCartesianFibration_of_quasicategoryIsofibrations_of_kanComplex
  rw [← show arrowEndpoints walk ≫ snd walk walk = arrowEndpoint walk 1 from lift_snd _ _]
  exact SSet.quasicategoryIsofibrations.comp_mem _ _ (quasicategoryIsofibrations_arrowEndpoints _)
    (SSet.quasicategoryIsofibrations.of_isPullback
      (IsPullback.of_isLimit_binaryFan_of_isTerminal (tensorProductIsBinaryProduct walk walk)
        terminalIsTerminal) (SSet.quasicategoryIsofibrations_terminal_from walk))

private theorem walk_isLocallySmall : IsLocallySmallQuasicategory.{0, 0} walk := fun _ _ ↦ by
  let : walk.KanComplex := walk_kanComplex
  exact ⟨_, fun _ ↦ inferInstance, rightMappingSpace_kanComplex _ _, 𝟙 _,
    simplicialGeometricWeakEquivalences.id_mem _⟩

private theorem walk_arrow_rlp_terminal :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      (terminal.from ((ihom (Δ[1] : SSet.{0})).obj walk)) := by
  intro A B i hi
  have : Mono i := hi
  have hMonoApp : ∀ d, Mono (((Δ[1] : SSet.{0}) ◁ i).app d) := by
    intro d
    rw [mono_iff_injective]
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have h1 : a₁ = a₂ := congrArg Prod.fst h
    have h2 : i.app d b₁ = i.app d b₂ := congrArg Prod.snd h
    exact Prod.ext h1 (((mono_iff_injective (i.app d)).1 inferInstance) h2)
  have hMonoWhisker : Mono ((Δ[1] : SSet.{0}) ◁ i) := NatTrans.mono_of_mono_app _
  constructor
  intro f g _
  have hWalk : HasLiftingProperty ((Δ[1] : SSet.{0}) ◁ i) (terminal.from walk) :=
    coherentIso.rlp_terminal_from _ hMonoWhisker
  let sq : CommSq (uncurry f) ((Δ[1] : SSet.{0}) ◁ i) (terminal.from walk) (terminal.from _) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  refine ⟨⟨⟨curry sq.lift, ?_, terminalIsTerminal.hom_ext _ _⟩⟩⟩
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, sq.fac_left]

private theorem walk_pullbackSubcategory_eq_top :
    arrowClassPullbackSubcategory walkArrows = ⊤ := by
  let : walk.KanComplex := walk_kanComplex
  have hFullTop : arrowClassFullSubcategory walkArrows = ⊤ := by
    ext e t
    simp [arrowClassFullSubcategory, mem_fullSubcategory_obj, walkArrows]
  ext d s
  simp only [Subfunctor.top_obj, Set.mem_univ, iff_true]
  intro a
  rw [isCartesianEdge_iff_shared]
  let e : (Δ[1] : SSet.{0}) ⟶ (arrowClassFullSubcategory walkArrows : SSet.{0}) :=
    a ≫ SSet.yonedaEquiv.symm s
  let : ((ihom (Δ[1] : SSet.{0})).obj walk).KanComplex := inferInstance
  let : (arrowClassFullSubcategory walkArrows : SSet.{0}).KanComplex := by
    apply SSet.KanComplex.iff.2
    intro n i faces compat
    obtain ⟨g, hg⟩ := SSet.KanComplex.hornFilling (compat.desc ≫ (arrowClassFullSubcategory walkArrows).ι)
    let g' : (Δ[n + 1] : SSet.{0}) ⟶ (arrowClassFullSubcategory walkArrows : SSet.{0}) :=
      Subcomplex.lift g (by rw [hFullTop]; exact le_top)
    refine ⟨g', fun j hj ↦ ?_⟩
    apply (cancel_mono (arrowClassFullSubcategory walkArrows).ι).1
    rw [Category.assoc, Subcomplex.lift_ι]
    calc
      stdSimplex.δ j ≫ g = SSet.horn.ι i j hj ≫ (Λ[n + 1, i].ι ≫ g) := by simp
      _ = SSet.horn.ι i j hj ≫ (compat.desc ≫ (arrowClassFullSubcategory walkArrows).ι) := by rw [← hg]
      _ = faces j hj ≫ (arrowClassFullSubcategory walkArrows).ι := by
        rw [← Category.assoc, compat.ι_desc j hj]
  -- Since `arrowClassFullSubcategory walkArrows` is Kan, every edge lies in its equivalence core.
  let K := (arrowClassFullSubcategory walkArrows : SSet.{0})
  let l := (equivalenceCoreLiftEquiv K K).symm (𝟙 K)
  have hl : l ≫ (equivalenceCore K).ι = 𝟙 K := (equivalenceCoreLiftEquiv K K).apply_symm_apply (𝟙 K)
  have hMemCore : SSet.yonedaEquiv e ∈ (equivalenceCore K).obj (op ⦋1⦌) := by
    have hEq := ConcreteCategory.congr_hom (NatTrans.congr_app hl (op ⦋1⦌)) (SSet.yonedaEquiv e)
    change ((equivalenceCore K).ι.app (op ⦋1⦌) (l.app (op ⦋1⦌) (SSet.yonedaEquiv e))) =
      SSet.yonedaEquiv e at hEq
    rw [← hEq]
    exact (l.app (op ⦋1⦌) (SSet.yonedaEquiv e)).property
  have hIso : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv e))) :=
    (edge_mem_equivalenceCore_iff_isIso_homMk (Edge.mk' (SSet.yonedaEquiv e))).mp hMemCore
  let : InnerFibration (arrowClassTarget walkArrows) := arrowClassTarget_innerFibration walkArrows
  exact LeanFormalizations.Quasicategories.isCartesianEdge_of_invStruct
    (arrowClassTarget walkArrows) e ((isIso_homMk_iff_nonempty_invStruct _).1 hIso)

/-- On the walking isomorphism `walk`, the non-identity moving edge `walkEdge : x₀ ⟶ x₁` itself
classifies the class of all morphisms `Set.univ`. -/
theorem classifiesArrowClass_walkEdge : ClassifiesArrowClass walkArrows walkEdge := by
  let : walk.KanComplex := walk_kanComplex
  rw [classifiesArrowClass_iff (Set.mem_univ walkEdge)]
  apply SimplicialMap.isHFinal_of_isFinal
  intro n f _
  have hTop := walk_pullbackSubcategory_eq_top
  have hLift := walk_arrow_rlp_terminal _ (MorphismProperty.monomorphisms.infer_property (boundary (n + 1)).ι)
  let sq : CommSq (f ≫ (arrowClassPullbackSubcategory walkArrows).ι ≫
      (arrowClassFullSubcategory walkArrows).ι) (boundary (n + 1)).ι
      (terminal.from ((ihom (Δ[1] : SSet.{0})).obj walk))
      (terminal.from (Δ[n + 1] : SSet.{0})) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  let gFull : (Δ[n + 1] : SSet.{0}) ⟶ (arrowClassFullSubcategory walkArrows : SSet.{0}) :=
    Subcomplex.lift sq.lift (by
      intro d x _
      simp [arrowClassFullSubcategory, mem_fullSubcategory_obj, walkArrows])
  have hgFull : gFull ≫ (arrowClassFullSubcategory walkArrows).ι = sq.lift :=
    Subcomplex.lift_ι _ _
  let g : (Δ[n + 1] : SSet.{0}) ⟶ (arrowClassPullbackSubcategory walkArrows : SSet.{0}) :=
    Subcomplex.lift gFull (by rw [hTop]; exact le_top)
  have hg : g ≫ (arrowClassPullbackSubcategory walkArrows).ι = gFull :=
    Subcomplex.lift_ι _ _
  refine ⟨g, ?_⟩
  apply (cancel_mono ((arrowClassPullbackSubcategory walkArrows).ι ≫
    (arrowClassFullSubcategory walkArrows).ι)).1
  rw [Category.assoc, ← Category.assoc g, hg, hgFull]
  exact sq.fac_left

/-- The target `x₁` of the non-identity edge `walkEdge` is a classifying object for `Set.univ`
in `walk`. -/
theorem isClassifyingObject_walk_x1 : IsClassifyingObject walkArrows coherentIso.x₁ := by
  refine ⟨walkEdge, ?_, classifiesArrowClass_walkEdge⟩
  rw [walkEdge, stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.tgt_eq]
  exact Equiv.apply_symm_apply _ _

/-- Applying the forward direction of HTT Proposition 6.1.6.3 to `walk`: `arrowClassPresheaf`
preserves all `0`-small limits, and both distinct slices (at `x₀` and `x₁`) and their presheaf
values are essentially `0`-small. -/
theorem walk_classifyingObject_consequences :
    PreservesSmallLimits.{0, 1} (arrowClassPresheaf walkArrows) ∧
      IsEssentiallySmallQuasicategory.{0} (arrowClassSlice walkArrows coherentIso.x₀ : SSet.{0}) ∧
      IsEssentiallySmallQuasicategory.{0} (arrowClassSlice walkArrows coherentIso.x₁ : SSet.{0}) ∧
      IsEssentiallySmallSpace.{0}
        (spaces.vertexEquiv ((arrowClassPresheaf walkArrows).app (op ⦋0⦌)
          (ULift.up (SSet.opObjEquiv.symm coherentIso.x₁)))).obj := by
  let : walk.KanComplex := walk_kanComplex
  have hS : IsPullbackStableArrowClass walkArrows := fun _ _ _ ↦ Set.mem_univ _
  have hz := isClassifyingObject_walk_x1
  have hLim : PreservesSmallLimits.{0, 1} (arrowClassPresheaf walkArrows) :=
    hz.preservesSmallLimits_arrowClassPresheaf hS walkArrowTarget
  have hSlice0 := hz.essentiallySmall_arrowClassSlice walk_isLocallySmall hS walkArrowTarget coherentIso.x₀
  have hSlice1 := hz.essentiallySmall_arrowClassSlice walk_isLocallySmall hS walkArrowTarget coherentIso.x₁
  have hVal1 := (essentiallySmall_arrowClassPresheaf_value_iff_slice
    walk_isLocallySmall hS walkArrowTarget coherentIso.x₁).2 hSlice1
  exact ⟨hLim, hSlice0, hSlice1, hVal1⟩

/-! ### Example 2: Necessity of Condition (2) — no object classifier for `Set.univ` in `spaces.{u}` -/

private abbrev ptSpace : spaces.{u} _⦋0⦌ := spaces.ofKan (discreteKan PUnit.{u + 1})

private def discreteToPointArrow (A : Type u) : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
  SSet.yonedaEquiv.symm
    (spacesEdgeOfHom (discreteKanFunctor.{u}.map (TypeCat.ofHom fun _ : A ↦ PUnit.unit))).edge

private theorem discreteToPointArrow_src (A : Type u) :
    stdSimplex.δ (1 : Fin 2) ≫ discreteToPointArrow A =
      SSet.yonedaEquiv.symm (spaces.ofKan (discreteKan A)) := by
  rw [discreteToPointArrow]
  exact (spacesEdgeOfHom _).δ_one_yonedaEquiv_symm

private theorem discreteToPointArrow_tgt (A : Type u) :
    stdSimplex.δ (0 : Fin 2) ≫ discreteToPointArrow A =
      SSet.yonedaEquiv.symm ptSpace.{u} := by
  rw [discreteToPointArrow]
  exact (spacesEdgeOfHom _).δ_zero_yonedaEquiv_symm

/-- The full slice `arrowClassSlice Set.univ *` in `spaces.{u}` is not essentially `u`-small:
distinct cardinals in `Cardinal.{u}` yield non-isomorphic discrete spaces over `*`. -/
theorem not_essentiallySmall_arrowClassSlice_univ_spaces :
    ¬ IsEssentiallySmallQuasicategory.{u}
      (arrowClassSlice (Set.univ : Set ((Δ[1] : SSet.{u + 1}) ⟶ spaces.{u})) ptSpace.{u} :
        SSet.{u + 1}) := by
  intro hSmall
  obtain ⟨D, hDsmall, hDq, f, hf⟩ := hSmall
  let : D.Quasicategory := hDq
  let : (simplicialOvercategory (SSet.yonedaEquiv.symm ptSpace.{u})).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (arrowClassSlice (Set.univ : Set ((Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}))
      ptSpace.{u} : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hEssSurj := ((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse f).1 hf).1
  let proj : (arrowClassSlice (Set.univ : Set ((Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}))
      ptSpace.{u} : SSet.{u + 1}) ⟶ spaces.{u} :=
    (arrowClassSlice _ _).ι ≫ simplicialOvercategoryProjection _
  -- For each cardinal `c : Cardinal.{u}`, pick a representative type `A := c.out`, form the arrow
  -- `discreteToPointArrow A`, and choose a preimage vertex `d : D₀` under `f`.
  let mkObj (A : Type u) :
      (arrowClassSlice (Set.univ : Set ((Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}))
        ptSpace.{u} : SSet.{u + 1}) _⦋0⦌ :=
    ⟨(overcategoryPointEdgeEquiv ptSpace.{u}).symm
      ⟨discreteToPointArrow A, discreteToPointArrow_tgt A⟩,
      (mem_fullSubcategory_obj_zero _ _).2 (Set.mem_univ _)⟩
  have hProjObj (A : Type u) :
      proj.app (op ⦋0⦌) (mkObj A) = spaces.ofKan (discreteKan A) := by
    have hSrc := overcategoryPointEdge_source ptSpace.{u} (mkObj A).val
    have hEdge : overcategoryPointEdge ptSpace.{u} (mkObj A).val = discreteToPointArrow A := by
      rw [← overcategoryPointEdgeEquiv_apply_val]
      exact congrArg Subtype.val ((overcategoryPointEdgeEquiv ptSpace.{u}).apply_symm_apply _)
    rw [hEdge, discreteToPointArrow_src] at hSrc
    exact SSet.yonedaEquiv.symm.injective hSrc.symm
  have hPre (c : Cardinal.{u}) :
      ∃ d : D _⦋0⦌, Nonempty (HomotopyCategory.mk ((f ≫ proj).app (op ⦋0⦌) d) ≅
        HomotopyCategory.mk (spaces.ofKan (discreteKan c.out))) := by
    obtain ⟨d, ⟨e⟩⟩ := hEssSurj.mem_essImage (HomotopyCategory.mk (mkObj c.out))
    induction d using HomotopyCategory.rec with
    | mk d =>
      let e' := (mapHomotopyCategory proj).mapIso e
      exact ⟨d, ⟨e' ≪≫ eqToIso (congrArg HomotopyCategory.mk (hProjObj c.out))⟩⟩
  let g : Cardinal.{u} → D _⦋0⦌ := fun c ↦ (hPre c).choose
  have hgInj : Function.Injective g := by
    intro c₁ c₂ heq
    obtain ⟨e₁⟩ := (hPre c₁).choose_spec
    obtain ⟨e₂⟩ := (hPre c₂).choose_spec
    have hIso : HomotopyCategory.mk (spaces.ofKan (discreteKan c₁.out)) ≅
        HomotopyCategory.mk (spaces.ofKan (discreteKan c₂.out)) :=
      e₁.symm ≪≫ eqToIso (congrArg (fun d ↦ HomotopyCategory.mk ((f ≫ proj).app (op ⦋0⦌) d)) heq) ≪≫ e₂
    have hEquiv : c₁.out ≃ c₂.out :=
      (π₀DiscreteKanEquiv c₁.out).symm.trans
        ((spacesπ₀.mapIso hIso).toEquiv.trans (π₀DiscreteKanEquiv c₂.out))
    rw [← Cardinal.mk_out c₁, ← Cardinal.mk_out c₂]
    exact Cardinal.mk_congr hEquiv
  let : Small.{u} (D _⦋0⦌) := hDsmall (op ⦋0⦌)
  exact not_small_cardinal.{u} (small_of_injective hgInj)

/-- **Lurie's remark following HTT Proposition 6.1.6.3 (printed p. 566):**
`spaces.{u}` is presentable with universal `u`-small colimits and the class `Set.univ` of all
morphisms is local, yet `Set.univ` has no classifying object in `spaces.{u}` because its slice
over `*` is not essentially `u`-small. -/
theorem not_exists_classifyingObject_univ_spaces :
    IsPresentableQuasicategory.{u, u + 1} spaces.{u} ∧
      HasSmallUniversalColimits.{u + 1, u} spaces.{u} ∧
      LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u}
        (Set.univ : Set ((Δ[1] : SSet.{u + 1}) ⟶ spaces.{u})) ∧
      ¬ ∃ z : spaces.{u} _⦋0⦌,
        IsClassifyingObject (Set.univ : Set ((Δ[1] : SSet.{u + 1}) ⟶ spaces.{u})) z := by
  have hPres : IsPresentableQuasicategory.{u, u + 1} spaces.{u} := isPresentableQuasicategory_spaces
  have hUniv : HasSmallUniversalColimits.{u + 1, u} spaces.{u} := spaces_hasSmallUniversalColimits_original
  have hLoc : LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u}
      (Set.univ : Set ((Δ[1] : SSet.{u + 1}) ⟶ spaces.{u})) :=
    LocalMorphismClasses.isLocalMorphismClass_univ_spaces
  refine ⟨hPres, hUniv, hLoc, ?_⟩
  rintro ⟨z, hz⟩
  have hp := arrowTarget_isCartesianFibration_of_hasSmallUniversalColimits hUniv
  exact not_essentiallySmall_arrowClassSlice_univ_spaces
    (hz.essentiallySmall_arrowClassSlice hPres.1.1 hLoc.1 hp ptSpace.{u})

/-! ### Example 3: Necessity of Condition (1) — the empty class in `spaces.{0}` -/

/-- The empty class in `spaces.{0}` is pullback-stable and has essentially `0`-small (empty)
slices at every object, yet is not local and admits no classifying object. -/
theorem empty_class_spaces_not_local_and_no_classifyingObject :
    IsPullbackStableArrowClass (∅ : Set ((Δ[1] : SSet.{1}) ⟶ spaces.{0})) ∧
      (∀ z : spaces.{0} _⦋0⦌,
        IsEssentiallySmallQuasicategory.{0}
          (arrowClassSlice (∅ : Set ((Δ[1] : SSet.{1}) ⟶ spaces.{0})) z : SSet.{1})) ∧
      ¬ LocalMorphismClasses.IsLocalMorphismClass.{1, 0}
        (∅ : Set ((Δ[1] : SSet.{1}) ⟶ spaces.{0})) ∧
      ¬ ∃ z : spaces.{0} _⦋0⦌,
        IsClassifyingObject (∅ : Set ((Δ[1] : SSet.{1}) ⟶ spaces.{0})) z := by
  refine ⟨fun _ _ h0 ↦ h0.elim, fun z ↦ ?_, ?_, ?_⟩
  · -- Every slice `arrowClassSlice ∅ z` is empty, hence `0`-small.
    let S0 : (simplicialOvercategory (SSet.yonedaEquiv.symm z)).Subcomplex :=
      arrowClassSlice (∅ : Set ((Δ[1] : SSet.{1}) ⟶ spaces.{0})) z
    let : (simplicialOvercategory (SSet.yonedaEquiv.symm z)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    refine ⟨S0.toSSet, fun d ↦ ?_, fullSubcategory_quasicategory _, 𝟙 _,
      categoricalEquivalences.id_mem _⟩
    have : IsEmpty (S0.toSSet.obj d) := by
      refine ⟨fun s ↦ ?_⟩
      have hv := (mem_fullSubcategory_obj _ _).1 s.property (SimplexCategory.const ⦋0⦌ d.unop 0)
      exact hv
    infer_instance
  · intro hLoc
    -- An empty class cannot contain the empty coproduct arrow `id_∅`.
    have hEmptySmall : FunctorToTypes.Small.{0} (⊥_ SSet.{1}) := fun d ↦ by
      have : IsEmpty ((⊥_ SSet.{1}).obj d) :=
        ⟨fun x ↦ (Limits.initialIsInitial.to (nerve (Discrete PEmpty.{2}))).app d x
          |>.obj 0 |>.as.elim⟩
      infer_instance
    obtain ⟨q, _, hcol⟩ := @exists_colimitDiagram_spaces.{0} (⊥_ SSet.{1}) hEmptySmall (initial.to _)
    let α : simplicialRightCone (⊥_ SSet.{1}) ⟶ (ihom (Δ[1] : SSet.{1})).obj spaces.{0} :=
      curry (snd (Δ[1] : SSet.{1}) _ ≫ q)
    have hEnd (i : Fin 2) : α ≫ arrowEndpoint spaces.{0} i = q := by
      dsimp only [α]
      rw [curry_arrowEndpoint, leftCylinderEndpoint, ← Category.assoc, lift_snd, Category.id_comp]
    have hCartBase : IsCartesianTransformation (simplicialRightConeDiagram.app (⊥_ SSet.{1}) ≫ α) := by
      intro e
      have : IsEmpty ((⊥_ SSet.{1}) _⦋0⦌) :=
        ⟨fun x ↦ (Limits.initialIsInitial.to (nerve (Discrete PEmpty.{2}))).app (op ⦋0⦌) x
          |>.obj 0 |>.as.elim⟩
      exact (this.false (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).elim
    have hMemBase : ∀ k : (⊥_ SSet.{1}) _⦋0⦌, arrowVertexEquiv spaces.{0}
        ((simplicialRightConeDiagram.app (⊥_ SSet.{1}) ≫ α).app (op ⦋0⦌) k) ∈ (∅ : Set _) := by
      intro k
      have : IsEmpty ((⊥_ SSet.{1}) _⦋0⦌) :=
        ⟨fun x ↦ (Limits.initialIsInitial.to (nerve (Discrete PEmpty.{2}))).app (op ⦋0⦌) x
          |>.obj 0 |>.as.elim⟩
      exact (this.false k).elim
    exact (hLoc.2 (⊥_ SSet.{1}) α (hEnd 0 ▸ hcol) (hEnd 1 ▸ hcol) hCartBase hMemBase).2
  · rintro ⟨z, f, -, hf⟩
    exact hf.mem

end

end HigherToposTheory.Examples.ClassifyingObjectCharacterization
