module

public import HigherToposTheory.Chapter1.SpacesComponents
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.UniversalArrowLeftAdjoint
public import HigherToposTheory.Chapter7.CoherentGlobalSections
public import HigherToposTheory.Chapter7.ParacompactBasisUniversalArrow
public import HigherToposTheory.Chapter7.InverseImageSheaves
public import HigherToposTheory.Chapter7.ParacompactConstantSheafFunctor
public import HigherToposTheory.Chapter7.DirectImageSheaves
public import HigherToposTheory.Chapter7.ConstantRealizationProduct
public import HigherToposTheory.Chapter7.RelativeSheafificationMappingSpace
public import HigherToposTheory.Chapter7.RelativeSingularBasisSheaf
public import HigherToposTheory.Chapter7.StrictPresheafMappingComparison
public import Mathlib.Topology.Homotopy.Basic

import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter2.CocartesianEdges
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.AdjunctionIntervalMappingProjection
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import HigherToposTheory.Chapter5.AdjunctionOppositeInterval
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories
import HigherToposTheory.Chapter5.CartesianCorrespondenceMapping
import HigherToposTheory.Chapter5.ConsecutiveCocartesianLifts
import HigherToposTheory.Chapter5.EdgeFunctorAdjoints
import HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import HigherToposTheory.Chapter5.LocalizationUnitCriterion
import HigherToposTheory.Chapter7.BasisSheaves
import HigherToposTheory.Chapter7.SheafBasisEquivalences
import HigherToposTheory.Chapter7.SpacesPointClasses
import HigherToposTheory.Chapter7.StrictSheafPresentations
import all HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.StrictArrowDiagrams
import all HigherToposTheory.Chapter7.BasisSheaves
import all HigherToposTheory.Chapter7.CoherentSpaceSheaves
import all HigherToposTheory.Chapter7.RelativeSingularBasisSheaf
import all HigherToposTheory.Chapter7.RelativeSingularSectionsSheaf
import all HigherToposTheory.Chapter7.StrictPresheafMappingComparison
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
import Mathlib.Topology.UnitInterval

/-!
# Constant sheaves on paracompact spaces (HTT Theorem 7.1.0.1)

Formalizes [HTT Theorem 7.1.0.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=708)
(April 9, 2017, printed p. 690, §7.1.0): let `X` be a paracompact Hausdorff space, let
`p_* : Shv(X; 𝒮) ⟶ Shv(*; 𝒮) ≃ 𝒮` be the direct image along `X ⟶ *` with left adjoint `p^*`,
and let `K` be a Kan complex. Then `π₀ (p_* p^* K)` is in bijection with the set `[X, |K|]` of
homotopy classes of continuous maps from `X` to the geometric realization of `K`.

* `trivialKanFibrations_sheafGlobalSections_punit`: global sections `Shv(*; 𝒮) ⟶ 𝒮` is a trivial
  Kan fibration; `pointSheafFunctor` is a strict section, adjoint on both sides.
* `isQuasicategoryLeftAdjoint_constantSheafPullback`:
  `p^* = Γ_* ≫ constantSheafFunctor (ULift X)` is left
  adjoint to `p_* = sheafDirectImage p 𝒮`.
* `homotopyClassesEquivPi0RelativeSingular`: `[X, |K|] ≃ π₀ (Sing_X(X × |K|)(X))`.
* `paracompactConstantSheafIso`: for a specified adjunction `adj : p^* ⊣ p_*` on homotopy
  categories and a specified identification `i : K_*(⊤) ≅ K`, the equivalence
  `p^* K_* ≅ Sing_X(X × |K|)`, characterized (`paracompactConstantSheafIso_spec`,
  `eq_paracompactConstantSheafIso_hom`) as adjoint to `i` followed by the constant sections
  `σ ↦ ((x, t) ↦ (x, |σ|(t)))`.
* `paracompact_constantSheaf_equiv`: the theorem, the bijection
  `φ : [X, |K|] ≃ π₀((p_* p^* K_*)(⊤))` induced by that comparison. It depends only on `adj` and
  `i`; no choice is made.
* `paracompact_constantSheaf_bijection`: the existence form, for every left adjoint `p^*` of `p_*`
  and every `K_*` whose value is equivalent to `K`.

The comparison rests on `isUniversalArrow_constantSectionsSheafEdge`
(`ParacompactConstantSheafFunctor`): the constant sections `K ⟶ Γ(Sing_X(X × |K|))` form a
universal arrow for `Γ`, by the mapping-space form of HTT Theorem 7.1.4.3 and the constant case
of HTT Proposition 7.1.5.1. Naturality of `φ` in `X` and `K`, and its comparison with the map of
HTT Remark 7.1.0.2 for non-paracompact `X`, are not formalized.

The identification of the comparison through the constant sections (`constantSections`,
`homotopyClassesEquivOfIso`, `exists_iso_homEquiv_eq_of_universalArrow`) follows windshower's
offered repair on the review of this result; the construction for an arbitrary `p^*` follows the
adapter outlined by Yonoha.
-/

public section

open CategoryTheory Convexity EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits
  MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet TopologicalSpace
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory.PointwiseKanExtension
open HigherToposTheory.SpacesOverBaseModel
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse rightMappingSpaceMap_comp rightMappingSpacePostcompose
    toKanHomotopyCategory quasicategory_op)
open scoped Simplicial unitInterval SSet.modelCategoryQuillen CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### `Shv(*; 𝒮) ≃ 𝒮` and the constant-sheaf pullback `p^* ⊣ p_*` -/

section PointSheafAndPullback

/-- Global sections on a point `Γ_* : Shv(*; 𝒮) ⟶ 𝒮` is a trivial Kan fibration. -/
theorem trivialKanFibrations_sheafGlobalSections_punit :
    trivialKanFibrations (sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u}) := by
  let pt := ULift.{u + 1} PUnit.{u + 1}
  let B0 : Set (Opens pt) := {⊤}
  have hB0 : Opens.IsBasis B0 := by
    rw [Opens.isBasis_iff_nbhd]
    intro U x hx
    refine ⟨⊤, Set.mem_singleton ⊤, trivial, fun y _ ↦ ?_⟩
    exact Subsingleton.elim y x ▸ hx
  have hinf : ∀ V ∈ B0, ∀ W ∈ B0, V ⊓ W ∈ B0 := by
    rintro V rfl W rfl
    exact Set.mem_singleton_iff.2 (top_inf_eq (⊤ : Opens pt))
  let N := nerve (Opens pt)ᵒᵖ
  let P := posetObjProp (fun V : Opens pt ↦ V ∈ B0)
  let : ((ihom N).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom (fullSubcategory N P : SSet.{u + 1})).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  -- Step 1: `sheavesOfSpace pt spaces = pointwiseRightExtensions N P spaces`.
  have hEqSheaf : sheavesOfSpace pt spaces.{u} = pointwiseRightExtensions N P spaces.{u} := by
    apply le_antisymm
    · intro d x hx
      rw [mem_fullSubcategory_obj] at hx ⊢
      exact fun v ↦ IsSheaf.isPointwiseRightKanExtension_basis hB0 hinf (hx v)
    · intro d x hx
      rw [mem_fullSubcategory_obj] at hx ⊢
      intro v
      have hRKE := hx v
      refine isSheaf_of_isPointwiseRightKanExtension hB0 _ hRKE ?_
      intro U S _ _ hScov
      have hUtop : U = ⟨⊤, Set.mem_singleton ⊤⟩ := Subtype.ext U.2
      obtain ⟨V, hVS, _⟩ := Set.mem_iUnion₂.1 (hScov (show ULift.up PUnit.unit ∈ U.1 from hUtop ▸ trivial))
      have hVU : V = U := Subtype.ext (V.2.trans U.2.symm)
      exact isLimitDiagram_posetCone_of_prop _ (hVU ▸ hVS)
  -- Step 2: `commaLimitDiagrams N P spaces = ⊤`.
  have hEqComma : commaLimitDiagrams N P spaces.{u} = ⊤ := by
    apply le_antisymm le_top
    intro d x _
    rw [mem_fullSubcategory_obj]
    intro v
    change HasRelativeCommaLimits P
      ((functionSpaceVertexEquiv _ spaces.{u}).symm
        (((ihom (fullSubcategory N P : SSet.{u + 1})).obj spaces.{u}).map v.op x))
      (terminal.from spaces.{u}) (terminal.from N)
    intro y
    obtain ⟨U, rfl⟩ := nerveVertex_surjective y
    let e := posetRightCommaIso (fun V : Opens pt ↦ V ∈ B0) U.unop
    have : Small.{u} (posetSubBelow (fun V : Opens pt ↦ V ∈ B0) U.unop) := by
      have : Subsingleton (posetSubBelow (fun V : Opens pt ↦ V ∈ B0) U.unop) :=
        ⟨fun a b ↦ Subtype.ext (a.2.2.trans b.2.2.symm)⟩
      infer_instance
    have : FunctorToTypes.Small.{u} (nerve (posetSubBelow (fun V : Opens pt ↦ V ∈ B0) U.unop)ᵒᵖ) :=
      small_nerve_op
    let F0 := (functionSpaceVertexEquiv _ spaces.{u}).symm
      (((ihom (fullSubcategory N P : SSet.{u + 1})).obj spaces.{u}).map v.op x)
    let diag := coLinkProjection (fullSubcategory N P).ι
      (SSet.yonedaEquiv.symm (posetOpVertex U.unop)) ≫ F0
    obtain ⟨q, hq, _, hql⟩ := exists_limitDiagram_spaces (e.hom ≫ diag)
    refine ⟨simplicialLeftConeFunctor.map e.inv ≫ q, ?_, terminal.hom_ext _ _, ?_⟩
    · change simplicialLeftConeDiagram.app _ ≫ simplicialLeftConeFunctor.map e.inv ≫ q = diag
      refine (simplicialLeftConeDiagram.naturality_assoc e.inv q).symm.trans ?_
      exact (congrArg (e.inv ≫ ·) hq).trans (Iso.inv_hom_id_assoc _ _)
    · exact (isRelativeLimitDiagram_terminal_iff _).2
        ((isLimitDiagram_restrict_iff_of_op_cofinal
          (isCofinal_of_isIso (opFunctor.mapIso e).inv) q).1 hql)
  -- Step 3: `fullSubcategory N P ≅ Δ[0]`, hence `(ihom (fullSubcategory N P)).obj spaces ≅ spaces`.
  let topSub : (fullSubcategory N P : SSet.{u + 1}) _⦋0⦌ :=
    ⟨posetOpVertex (⊤ : Opens pt), by
      rw [mem_fullSubcategory_obj_zero]; exact Set.mem_singleton ⊤⟩
  let ePt : (fullSubcategory N P : SSet.{u + 1}) ≅ (Δ[0] : SSet.{u + 1}) :=
    { hom := stdSimplex.isTerminalObj₀.from _
      inv := SSet.const topSub
      hom_inv_id := by
        apply (cancel_mono (fullSubcategory N P).ι).1
        apply nerve_thin_hom_ext
        intro z
        change posetOpVertex (⊤ : Opens pt) = z.val
        have hP := (mem_fullSubcategory_obj_zero P z.val).1 z.property
        obtain ⟨W, hW⟩ := nerveVertex_surjective z.val
        rw [← hW] at hP ⊢
        have hWtop : W.unop = ⊤ := hP
        change posetOpVertex (⊤ : Opens pt) = posetOpVertex W.unop
        rw [hWtop]
      inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _ }
  let eEv : (ihom (fullSubcategory N P : SSet.{u + 1})).obj spaces.{u} ≅ spaces.{u} :=
    { hom := evalAtVertex topSub spaces.{u}
      inv := curry (snd _ spaces.{u})
      hom_inv_id := by
        apply uncurry_injective
        rw [uncurry_natural_left, uncurry_curry]
        change (_ ◁ evalAtVertex topSub spaces.{u}) ≫ snd _ spaces.{u} =
          uncurry (𝟙 ((ihom (fullSubcategory N P : SSet.{u + 1})).obj spaces.{u}))
        rw [CartesianMonoidalCategory.whiskerLeft_snd,
          show evalAtVertex topSub spaces.{u} = lift (SSet.const topSub) (𝟙 _) ≫ uncurry (𝟙 _) from by
            simpa only [Category.id_comp] using comp_evalAtVertex topSub (𝟙 _),
          ← Category.assoc]
        have hlift : snd (fullSubcategory N P : SSet.{u + 1})
              ((ihom (fullSubcategory N P : SSet.{u + 1})).obj spaces.{u}) ≫
            lift (SSet.const topSub) (𝟙 _) = 𝟙 _ := by
          apply CartesianMonoidalCategory.hom_ext
          · apply (Iso.cancel_iso_hom_right _ _ ePt).1
            exact stdSimplex.isTerminalObj₀.hom_ext _ _
          · simp
        rw [hlift, Category.id_comp]
      inv_hom_id := by
        rw [comp_evalAtVertex, uncurry_curry, CartesianMonoidalCategory.lift_snd] }
  let eSheaf : (sheavesOfSpace pt spaces.{u} : SSet.{u + 1}) ≅
      (pointwiseRightExtensions N P spaces.{u} : SSet.{u + 1}) :=
    { hom := Subcomplex.homOfLE hEqSheaf.le
      inv := Subcomplex.homOfLE hEqSheaf.ge
      hom_inv_id := by apply (cancel_mono (sheavesOfSpace pt spaces.{u}).ι).1; simp
      inv_hom_id := by apply (cancel_mono (pointwiseRightExtensions N P spaces.{u}).ι).1; simp }
  let eComma : (commaLimitDiagrams N P spaces.{u} : SSet.{u + 1}) ≅
      (ihom (fullSubcategory N P : SSet.{u + 1})).obj spaces.{u} :=
    { hom := (commaLimitDiagrams N P spaces.{u}).ι
      inv := Subcomplex.lift (𝟙 _) (by rw [hEqComma]; exact le_top)
      hom_inv_id := by
        apply (cancel_mono (commaLimitDiagrams N P spaces.{u}).ι).1
        rw [Category.assoc, Subcomplex.lift_ι, Category.comp_id, Category.id_comp]
      inv_hom_id := Subcomplex.lift_ι _ _ }
  have hFac : sheafGlobalSections pt spaces.{u} =
      eSheaf.hom ≫ pointwiseRightRestriction N P spaces.{u} ≫ eComma.hom ≫ eEv.hom := by
    dsimp only [sheafGlobalSections, sheafEvaluation, eSheaf, eComma, eEv]
    rw [← Category.assoc (pointwiseRightRestriction N P spaces.{u}),
      pointwiseRightRestriction_ι, ← Category.assoc, ← Category.assoc,
      Subcomplex.homOfLE_ι, Category.assoc, evalAtVertex_pre]
    rfl
  rw [hFac]
  have htriv := trivialKanFibrations_pointwiseRightRestriction N P spaces.{u}
  have : IsIso eSheaf.hom := eSheaf.isIso_hom
  have : IsIso (eComma ≪≫ eEv).hom := (eComma ≪≫ eEv).isIso_hom
  have h1 : trivialKanFibrations eSheaf.hom := trivialKanFibrations.of_isIso _
  have h2 : trivialKanFibrations (eComma.hom ≫ eEv.hom) :=
    trivialKanFibrations.of_isIso (eComma ≪≫ eEv).hom
  exact trivialKanFibrations.comp_mem _ _ h1 (trivialKanFibrations.comp_mem _ _ htriv h2)

private theorem exists_pointSheafFunctor_section :
    ∃ s : spaces.{u} ⟶ (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}),
      s ≫ sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} = 𝟙 spaces.{u} := by
  have hTriv := trivialKanFibrations_sheafGlobalSections_punit.{u}
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hTriv
  let botS : spaces.{u}.Subcomplex := ⊥
  have hMono : monomorphisms SSet.{u + 1} botS.ι := inferInstanceAs (Mono botS.ι)
  have hllp : HasLiftingProperty botS.ι
      (sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u}) := hTriv _ hMono
  let fromBot : (botS : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) :=
    { app := fun _ ↦ TypeCat.ofHom fun x ↦ x.2.elim
      naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro x; exact x.2.elim }
  have hSq : CommSq fromBot botS.ι
      (sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u}) (𝟙 spaces.{u}) :=
    ⟨by ext n x; exact x.2.elim⟩
  obtain ⟨l⟩ := (hllp.sq_hasLift hSq).exists_lift
  exact ⟨l.l, l.fac_right⟩

/-- A strict section `𝒮 ⟶ Shv(*; 𝒮)` of global sections on a point. -/
def pointSheafFunctor :
    spaces.{u} ⟶ (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) :=
  exists_pointSheafFunctor_section.choose

/-- `pointSheafFunctor` is a strict right inverse to global sections on a point. -/
@[reassoc (attr := simp)]
theorem pointSheafFunctor_comp_sheafGlobalSections :
    pointSheafFunctor.{u} ≫ sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} =
      𝟙 spaces.{u} :=
  exists_pointSheafFunctor_section.choose_spec

/-- On vertices, `pointSheafFunctor` preserves global sections on the nose. -/
@[simp]
theorem sheafValue_pointSheafFunctor_top (K : spaces.{u} _⦋0⦌) :
    sheafValue (pointSheafFunctor.app (op ⦋0⦌) K) ⊤ = K := by
  rw [← sheafGlobalSections_app_vertex]
  exact congrArg (fun f : spaces.{u} ⟶ spaces.{u} ↦ f.app (op ⦋0⦌) K)
    pointSheafFunctor_comp_sheafGlobalSections

/-- `sheafGlobalSections (ULift PUnit) spaces ≫ pointSheafFunctor` is homotopic to `𝟙`. -/
theorem areHomotopic_sheafGlobalSections_punit_comp_pointSheafFunctor :
    AreHomotopic
      (sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} ≫ pointSheafFunctor.{u})
      (𝟙 (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1})) := by
  have htriv := trivialKanFibrations_sheafGlobalSections_punit.{u}
  have hce : categoricalEquivalences
      (sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u}) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms,
      ← categoricalFibrations_inf_categoricalEquivalences] at htriv
    exact htriv.2
  obtain ⟨invG, h1, h2⟩ := exists_homotopyInverse hce
  have hEq : AreHomotopic pointSheafFunctor.{u} invG := by
    have ha := h1.comp_left pointSheafFunctor.{u}
    rw [Category.comp_id] at ha
    have hb : pointSheafFunctor.{u} ≫
        sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} ≫ invG = invG := by
      rw [← Category.assoc, pointSheafFunctor_comp_sheafGlobalSections, Category.id_comp]
    rw [hb] at ha
    exact ha.symm
  exact (hEq.comp_left _).trans h1

/-- Global sections on a point is left adjoint to `pointSheafFunctor`. -/
theorem isQuasicategoryLeftAdjoint_sheafGlobalSections_punit :
    IsQuasicategoryLeftAdjoint
      (sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u})
      pointSheafFunctor.{u} :=
  isQuasicategoryLeftAdjoint_of_areHomotopic_id
    areHomotopic_sheafGlobalSections_punit_comp_pointSheafFunctor
    (pointSheafFunctor_comp_sheafGlobalSections ▸ AreHomotopic.refl _)

/-- `pointSheafFunctor` is left adjoint to global sections on a point. -/
theorem isQuasicategoryLeftAdjoint_pointSheafFunctor :
    IsQuasicategoryLeftAdjoint
      pointSheafFunctor.{u}
      (sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u}) :=
  isQuasicategoryLeftAdjoint_of_areHomotopic_id
    (pointSheafFunctor_comp_sheafGlobalSections ▸ AreHomotopic.refl _)
    areHomotopic_sheafGlobalSections_punit_comp_pointSheafFunctor

/-- The continuous projection `p : ULift X ⟶ ULift *` to a point. -/
abbrev projectionToPoint (X : Type u) [TopologicalSpace X] :
    C(ULift.{u + 1} X, ULift.{u + 1} PUnit.{u + 1}) :=
  ContinuousMap.const (ULift.{u + 1} X) (ULift.up PUnit.unit)

/-- The constant-sheaf pullback functor `p^* : Shv(*; 𝒮) ⟶ Shv(X; 𝒮)` for a paracompact
Hausdorff space `X`. -/
def constantSheafPullback (X : Type u) [TopologicalSpace X] [T2Space X] [ParacompactSpace X] :
    (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) :=
  sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} ≫
    constantSheafFunctor (ULift.{u + 1} X)

/-- `constantSheafPullback X` is left adjoint to `sheafDirectImage (projectionToPoint X) spaces`. -/
theorem isQuasicategoryLeftAdjoint_constantSheafPullback (X : Type u) [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X] :
    IsQuasicategoryLeftAdjoint (constantSheafPullback X)
      (sheafDirectImage (projectionToPoint X) spaces.{u}) := by
  have hComp := isQuasicategoryLeftAdjoint_comp
    (sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u})
    (constantSheafFunctor (ULift.{u + 1} X))
    pointSheafFunctor.{u}
    (sheafGlobalSections (ULift.{u + 1} X) spaces.{u})
    isQuasicategoryLeftAdjoint_sheafGlobalSections_punit
    (constantSheafFunctor_isLeftAdjoint (ULift.{u + 1} X))
  have hDir : sheafDirectImage (projectionToPoint X) spaces.{u} ≫
      sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} =
      sheafGlobalSections (ULift.{u + 1} X) spaces.{u} := by
    dsimp only [sheafGlobalSections]
    rw [sheafDirectImage_sheafEvaluation]
    rfl
  have hHomot : AreHomotopic
      (sheafGlobalSections (ULift.{u + 1} X) spaces.{u} ≫ pointSheafFunctor.{u})
      (sheafDirectImage (projectionToPoint X) spaces.{u}) := by
    rw [← hDir, Category.assoc]
    simpa only [Category.comp_id] using
      areHomotopic_sheafGlobalSections_punit_comp_pointSheafFunctor.comp_left
        (sheafDirectImage (projectionToPoint X) spaces.{u})
  exact hComp.of_areHomotopic_right hHomot

end PointSheafAndPullback

/-! ### `[X, |K|] ≃ π₀(Sing_X(⊤, X × |K|))` and HTT Theorem 7.1.0.1 -/

section MainTheorem

/-- The set `[X, Y]` of homotopy classes of continuous maps from `X` to `Y`. -/
abbrev ContinuousMapHomotopyClasses (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] :
    Type u :=
  Quot (ContinuousMap.Homotopic (X := X) (Y := Y))

/-- The canonical bijection between homotopy classes of continuous maps `X ⟶ |K|` and
`π₀(Sing_X(⊤, X × |K|))`. -/
def homotopyClassesEquivPi0RelativeSingular (X : Type u) [TopologicalSpace X] (K : SSet.{u}) :
    ContinuousMapHomotopyClasses X |K| ≃
      π₀ (relativeSingularSet (trivialRealizationOver (TopCat.of X) K) ⊤) := by
  let pK := trivialRealizationOver (TopCat.of X) K
  let toVert (f : C(X, |K|)) : (relativeSingularSet pK ⊤) _⦋0⦌ :=
    (relativeSingularVertexEquiv pK ⊤).symm
      ⟨⟨fun x ↦ (x.1, f x.1), continuous_subtype_val.prodMk (f.continuous.comp continuous_subtype_val)⟩,
       fun _ ↦ rfl⟩
  let fromVert (v : (relativeSingularSet pK ⊤) _⦋0⦌) : C(X, |K|) :=
    ⟨fun x ↦ ((relativeSingularVertexEquiv pK ⊤ v).1 ⟨x, trivial⟩).2,
      continuous_snd.comp ((relativeSingularVertexEquiv pK ⊤ v).1.continuous.comp
        (continuous_id.subtype_mk _))⟩
  have hto_from (f : C(X, |K|)) : fromVert (toVert f) = f := by
    ext x
    dsimp only [fromVert, toVert]
    rw [Equiv.apply_symm_apply]
    rfl
  have hfrom_to (v : (relativeSingularSet pK ⊤) _⦋0⦌) : toVert (fromVert v) = v := by
    apply (relativeSingularVertexEquiv pK ⊤).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext; ext ⟨x, _⟩
    exact Prod.ext ((relativeSingularVertexEquiv pK ⊤ v).2 ⟨x, trivial⟩).symm rfl
  have hI0 : StdSimplex.homeomorphI
      ((default : StdSimplex ℝ (Fin 1)).map (SimplexCategory.δ (1 : Fin 2)).toOrderHom) = 0 := by
    apply Subtype.ext
    rw [StdSimplex.homeomorphI_apply_coe]
    change (Finsupp.mapDomain (SimplexCategory.δ (1 : Fin 2)).toOrderHom
      (default : StdSimplex ℝ (Fin 1)).weights) 1 = 0
    have hnot : (1 : Fin 2) ∉ Set.range (SimplexCategory.δ (1 : Fin 2)).toOrderHom := by
      rintro ⟨i, hi⟩
      have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      subst hi0
      exact (by decide : (0 : Fin 2) ≠ 1) hi
    exact Finsupp.mapDomain_of_notMem_range _ _ hnot
  have hI1 : StdSimplex.homeomorphI
      ((default : StdSimplex ℝ (Fin 1)).map (SimplexCategory.δ (0 : Fin 2)).toOrderHom) = 1 := by
    apply Subtype.ext
    rw [StdSimplex.homeomorphI_apply_coe]
    change (Finsupp.mapDomain (SimplexCategory.δ (0 : Fin 2)).toOrderHom
      (default : StdSimplex ℝ (Fin 1)).weights) ((SimplexCategory.δ (0 : Fin 2)).toOrderHom 0) = 1
    rw [Finsupp.mapDomain_apply_of_injective ((SimplexCategory.mono_iff_injective (f := SimplexCategory.δ (0 : Fin 2))).1 inferInstance)]
    change (StdSimplex.single (default : Fin 1) : StdSimplex ℝ (Fin 1)).weights 0 = 1
    simp
  refine
    { toFun := Quot.lift (fun f ↦ π₀.mk (toVert f)) (fun f₀ f₁ ⟨H⟩ ↦ ?_)
      invFun := π₀.lift (fun v ↦ Quot.mk _ (fromVert v)) (fun v₀ v₁ e ↦ ?_)
      left_inv := fun q ↦ by
        induction q using Quot.ind with
        | _ f => exact congrArg (Quot.mk _) (hto_from f)
      right_inv := fun c ↦ by
        induction c with
        | _ v => exact congrArg π₀.mk (hfrom_to v) }
  · -- Homotopy `H : f₀ ~ f₁` gives an edge `toVert f₀ ⟶ toVert f₁`.
    let sig : (relativeSingularSet pK ⊤) _⦋1⦌ :=
      ⟨⟨fun q ↦ (q.1.1, H (StdSimplex.homeomorphI q.2, q.1.1)),
        (continuous_subtype_val.comp continuous_fst).prodMk
          (H.continuous.comp ((StdSimplex.homeomorphI.continuous.comp continuous_snd).prodMk
            (continuous_subtype_val.comp continuous_fst)))⟩,
       fun _ ↦ rfl⟩
    refine π₀.sound (Edge.mk sig ?_ ?_)
    · apply Subtype.ext; ext ⟨u, w⟩
      have hw : w = default := Subsingleton.elim w default
      subst hw
      refine Prod.ext rfl ?_
      change H (StdSimplex.homeomorphI ((default : StdSimplex ℝ (Fin 1)).map (SimplexCategory.δ (1 : Fin 2)).toOrderHom), u.1) =
        f₀ u.1
      rw [hI0, H.apply_zero]
    · apply Subtype.ext; ext ⟨u, w⟩
      have hw : w = default := Subsingleton.elim w default
      subst hw
      refine Prod.ext rfl ?_
      change H (StdSimplex.homeomorphI ((default : StdSimplex ℝ (Fin 1)).map (SimplexCategory.δ (0 : Fin 2)).toOrderHom), u.1) =
        f₁ u.1
      rw [hI1, H.apply_one]
  · -- An edge `e : Edge v₀ v₁` gives a continuous homotopy `fromVert v₀ ~ fromVert v₁`.
    refine Quot.sound ⟨{
      toFun := fun q ↦ (e.edge.1 (⟨q.2, trivial⟩, StdSimplex.homeomorphI.symm q.1)).2
      continuous_toFun := continuous_snd.comp (e.edge.1.continuous.comp
        (((continuous_snd.subtype_mk _)).prodMk
          (StdSimplex.homeomorphI.symm.continuous.comp continuous_fst)))
      map_zero_left := fun x ↦ by
        have h0 : StdSimplex.homeomorphI.symm (0 : I) =
            (default : StdSimplex ℝ (Fin 1)).map (SimplexCategory.δ (1 : Fin 2)).toOrderHom := by
          apply StdSimplex.homeomorphI.injective
          rw [Homeomorph.apply_symm_apply, hI0]
        change (e.edge.1 (⟨x, trivial⟩, StdSimplex.homeomorphI.symm 0)).2 = _
        rw [h0]
        exact congrArg (fun v : (relativeSingularSet pK ⊤) _⦋0⦌ ↦ (v.1 (⟨x, trivial⟩, default)).2)
          e.src_eq
      map_one_left := fun x ↦ by
        have h1 : StdSimplex.homeomorphI.symm (1 : I) =
            (default : StdSimplex ℝ (Fin 1)).map (SimplexCategory.δ (0 : Fin 2)).toOrderHom := by
          apply StdSimplex.homeomorphI.injective
          rw [Homeomorph.apply_symm_apply, hI1]
        change (e.edge.1 (⟨x, trivial⟩, StdSimplex.homeomorphI.symm 1)).2 = _
        rw [h1]
        exact congrArg (fun v : (relativeSingularSet pK ⊤) _⦋0⦌ ↦ (v.1 (⟨x, trivial⟩, default)).2)
          e.tgt_eq }⟩

theorem sheafSections_relativeSingularSheaf_top (X : Type u) [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X] (K : SSet.{u}) :
    sheafSections (relativeSingularSheaf (trivialRealizationOver (TopCat.of X) K)) ⊤ =
      relativeSingularSet (trivialRealizationOver (TopCat.of X) K) ⊤ := by
  have hTop : (⊤ : Opens (ULift.{u + 1} (TopCat.of X))) ∈ liftedParacompactOpens (TopCat.of X) := by
    change ((Homeomorph.ulift.opensCongr ⊤ : Opens (TopCat.of X)) : Set (TopCat.of X)) ∈
      paracompactOpenBasis (TopCat.of X)
    rw [map_top]
    exact univ_mem_paracompactOpenBasis
  simpa only [map_top] using
    sheafSections_relativeSingularSheaf (trivialRealizationOver (TopCat.of X) K) hTop

/-- The bijection `[X, |K|] ≃ π₀ Γ(F)` induced by an equivalence `e` in `Shv(X; 𝒮)` from `F` to the
sheaf of sections of `X × |K| ⟶ X`: the bijection `homotopyClassesEquivPi0RelativeSingular`
followed by `π₀ Γ(e⁻¹)`. -/
@[expose] def homotopyClassesEquivOfIso (X : Type u) [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    (K : SSet.{u}) {F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (e : HomotopyCategory.mk F ≅
      HomotopyCategory.mk (relativeSingularSheaf (trivialRealizationOver (TopCat.of X) K))) :
    ContinuousMapHomotopyClasses X |K| ≃ π₀ (sheafSections F ⊤) := by
  let Γ := sheafGlobalSections (ULift.{u + 1} X) spaces.{u}
  let isoSp := (SSet.mapHomotopyCategory Γ).mapIso e
  have hobj : ∀ F, spacesπ₀.obj ((SSet.mapHomotopyCategory Γ).obj (HomotopyCategory.mk F)) =
      π₀ (sheafSections F ⊤) := by
    intro F
    rw [SSet.mapHomotopyCategory_obj_mk, spacesπ₀_obj, sheafGlobalSections_app_vertex]
  let eqPi0 : π₀ (sheafSections (relativeSingularSheaf (trivialRealizationOver (TopCat.of X) K)) ⊤) ≃
      π₀ (sheafSections F ⊤) :=
    (Equiv.cast (hobj _).symm).trans ((spacesπ₀.mapIso isoSp.symm).toEquiv.trans (Equiv.cast (hobj _)))
  exact (homotopyClassesEquivPi0RelativeSingular X K).trans
    ((Equiv.cast (congrArg π₀ (sheafSections_relativeSingularSheaf_top X K).symm)).trans eqPi0)

/-- **HTT Theorem 7.1.0.1 (global-sections form).** Let `X` be a paracompact Hausdorff space, `K` a
Kan complex, and `adj : c ⊣ Γ` a specified adjunction on homotopy categories for
`c = constantSheafFunctor (ULift.{u + 1} X)`. The bijection `[X, |K|] ≃ π₀(Γ(c(K)))` induced by
`leftAdjointConstantSectionsIso X adj K`, the equivalence `c(K) ≅ Sing_X(X × |K|)` adjoint to the
constant sections `σ ↦ ((x, t) ↦ (x, |σ|(t)))`. -/
@[expose] def paracompact_homotopyClasses_equiv_pi0_globalSections (X : Type u) [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X]
    (adj : SSet.mapHomotopyCategory (constantSheafFunctor (ULift.{u + 1} X)) ⊣
      SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} X) spaces.{u}))
    (K : SSet.{u}) [K.KanComplex] :
    ContinuousMapHomotopyClasses X |K| ≃
      π₀ (sheafSections
        ((constantSheafFunctor (ULift.{u + 1} X)).app (Opposite.op ⦋0⦌)
            (spaces.ofKan (KanCat.of K))) ⊤) :=
  homotopyClassesEquivOfIso X K (leftAdjointConstantSectionsIso X adj (KanCat.of K))

/-- `ho(Γ_*) : ho(Shv(*; 𝒮)) ⥤ ho(𝒮)` is an equivalence of categories. -/
theorem isEquivalence_mapHomotopyCategory_sheafGlobalSections_punit :
    (SSet.mapHomotopyCategory
      (sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u})).IsEquivalence := by
  have htriv := trivialKanFibrations_sheafGlobalSections_punit.{u}
  have hce : categoricalEquivalences
      (sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u}) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms,
      ← categoricalFibrations_inf_categoricalEquivalences] at htriv
    exact htriv.2
  exact ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
    hce).isEquivalence_mapHomotopyCategory

/-- The direct image `p_*` along `X ⟶ *` followed by global sections on `*` is global sections on
`X`, strictly. -/
theorem sheafDirectImage_comp_sheafGlobalSections_punit (X : Type u) [TopologicalSpace X] :
    sheafDirectImage (projectionToPoint X) spaces.{u} ≫
        sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} =
      sheafGlobalSections (ULift.{u + 1} X) spaces.{u} := by
  dsimp only [sheafGlobalSections]
  rw [sheafDirectImage_sheafEvaluation]
  rfl

/-- The global sections of `p_* F` are the global sections of `F`. -/
theorem sheafSections_sheafDirectImage_projectionToPoint_top (X : Type u) [TopologicalSpace X]
    (F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    sheafSections ((sheafDirectImage (projectionToPoint X) spaces.{u}).app (Opposite.op ⦋0⦌) F) ⊤ =
      sheafSections F ⊤ := by
  change (spaces.vertexEquiv (sheafValue _ ⊤)).obj = (spaces.vertexEquiv (sheafValue F ⊤)).obj
  rw [sheafValue_sheafDirectImage]
  rfl

/-- The constant sections `K ⟶ Γ_*(p_* Sing_X(X × |K|))` as a morphism of `ho(𝒮)`: the class of
`constantSectionsSheafEdge`, with its target written through `Γ_X = Γ_* ∘ p_*`. -/
@[expose] def constantSectionsDirectImageHom (X : Type u) [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X] (K : SSet.{u}) [K.KanComplex] :
    HomotopyCategory.mk (spaces.ofKan (KanCat.of K)) ⟶
      (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u})).obj
        ((SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u})).obj
          (HomotopyCategory.mk (relativeSingularSheaf (trivialRealizationOver (TopCat.of X) K)))) :=
  HomotopyCategory.homMk (constantSectionsSheafEdge (TopCat.of X) (KanCat.of K)) ≫
    eqToHom (by rw [← sheafDirectImage_comp_sheafGlobalSections_punit X]; rfl)

private theorem mapHomotopyCategory_comp_map' {B C D : SSet.{u + 1}} (r : D ⟶ B) (g : B ⟶ C)
    {y z : D.HomotopyCategory} (α : y ⟶ z) :
    (SSet.mapHomotopyCategory (r ≫ g)).map α =
      (SSet.mapHomotopyCategory g).map ((SSet.mapHomotopyCategory r).map α) := by
  obtain ⟨y₀, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective y
  obtain ⟨z₀, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective z
  exact (Category.comp_id _).symm.trans
    (((IntervalCorrespondence.mapHomotopyCategoryCompIso r g).hom.naturality α).trans
      (Category.id_comp _))

private theorem bijective_comp_map_of_eq {B C D : SSet.{u + 1}} {Q : D ⟶ C} {r : D ⟶ B}
    {g : B ⟶ C} (h : Q = r ≫ g) {x : C.HomotopyCategory} {y : D.HomotopyCategory}
    (f : x ⟶ (SSet.mapHomotopyCategory Q).obj y)
    (hf : ∀ z, Function.Bijective (fun α : y ⟶ z ↦ f ≫ (SSet.mapHomotopyCategory Q).map α))
    (z : D.HomotopyCategory) :
    Function.Bijective (fun α : y ⟶ z ↦ (f ≫ eqToHom (by rw [h]; rfl)) ≫
      (SSet.mapHomotopyCategory g).map ((SSet.mapHomotopyCategory r).map α)) := by
  subst h
  simp only [eqToHom_refl, Category.comp_id, ← mapHomotopyCategory_comp_map']
  exact hf z

/-- The identification `Γ_*(K_*) ≅ K` of a point sheaf `K_*` with a Kan complex `K`, from an
identification of the value `K_*(⊤)` with `K`. -/
@[expose] def pointSheafGlobalSectionsIso (K : SSet.{u}) [K.KanComplex]
    (K_pt : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (i : HomotopyCategory.mk (sheafValue K_pt ⊤) ≅ HomotopyCategory.mk (spaces.ofKan (KanCat.of K))) :
    (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u})).obj
        (HomotopyCategory.mk K_pt) ≅ HomotopyCategory.mk (spaces.ofKan (KanCat.of K)) :=
  eqToIso (by rw [SSet.mapHomotopyCategory_obj_mk, sheafGlobalSections_app_vertex]) ≪≫ i

/-- **The comparison `p^* K_* ⟶ Sing_X(X × |K|)` of HTT Theorem 7.1.0.1.** Let `adj : p^* ⊣ p_*` be a
specified adjunction on homotopy categories, and `i : K_*(⊤) ≅ K` a specified identification of a
point sheaf `K_*` with a Kan complex `K`. This is the morphism which corresponds under `adj` to the
unique `w : K_* ⟶ p_* Sing_X(X × |K|)` with `Γ_*(w) = i ≫ (constant sections)`; `Γ_*` is fully
faithful on homotopy categories. -/
@[expose] def paracompactConstantSheafComparison (X : Type u) [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X]
    {pStar : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})}
    (adj : SSet.mapHomotopyCategory pStar ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u}))
    (K : SSet.{u}) [K.KanComplex]
    (K_pt : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (i : HomotopyCategory.mk (sheafValue K_pt ⊤) ≅ HomotopyCategory.mk (spaces.ofKan (KanCat.of K))) :
    HomotopyCategory.mk (pStar.app (Opposite.op ⦋0⦌) K_pt) ⟶
      HomotopyCategory.mk (relativeSingularSheaf (trivialRealizationOver (TopCat.of X) K)) :=
  haveI := isEquivalence_mapHomotopyCategory_sheafGlobalSections_punit.{u}
  (adj.homEquiv (HomotopyCategory.mk K_pt)
      (HomotopyCategory.mk (relativeSingularSheaf (trivialRealizationOver (TopCat.of X) K)))).symm
    ((SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u})).preimage
      ((pointSheafGlobalSectionsIso K K_pt i).hom ≫ constantSectionsDirectImageHom X K))

/-- `paracompactConstantSheafComparison` is an isomorphism in `ho(Shv(X; 𝒮))`. -/
theorem isIso_paracompactConstantSheafComparison (X : Type u) [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X]
    {pStar : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})}
    (adj : SSet.mapHomotopyCategory pStar ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u}))
    (K : SSet.{u}) [K.KanComplex]
    (K_pt : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (i : HomotopyCategory.mk (sheafValue K_pt ⊤) ≅ HomotopyCategory.mk (spaces.ofKan (KanCat.of K))) :
    IsIso (paracompactConstantSheafComparison X adj K K_pt i) := by
  have := isEquivalence_mapHomotopyCategory_sheafGlobalSections_punit.{u}
  exact isIso_homEquiv_symm_preimage_of_bijective adj _ _ _
    (bijective_comp_map_of_eq (sheafDirectImage_comp_sheafGlobalSections_punit X).symm _
      (bijective_homMk_comp_map_of_universalArrow _ _
        (isUniversalArrow_constantSectionsSheafEdge (TopCat.of X) (KanCat.of K))))

/-- The comparison `p^* K_* ≅ Sing_X(X × |K|)` of HTT Theorem 7.1.0.1 as an isomorphism. -/
@[expose] def paracompactConstantSheafIso (X : Type u) [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X]
    {pStar : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})}
    (adj : SSet.mapHomotopyCategory pStar ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u}))
    (K : SSet.{u}) [K.KanComplex]
    (K_pt : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (i : HomotopyCategory.mk (sheafValue K_pt ⊤) ≅ HomotopyCategory.mk (spaces.ofKan (KanCat.of K))) :
    HomotopyCategory.mk (pStar.app (Opposite.op ⦋0⦌) K_pt) ≅
      HomotopyCategory.mk (relativeSingularSheaf (trivialRealizationOver (TopCat.of X) K)) :=
  haveI := isIso_paracompactConstantSheafComparison X adj K K_pt i
  asIso (paracompactConstantSheafComparison X adj K K_pt i)

/-- **Characterizing equation of the comparison.** Under `adj` and `Γ_*`, the comparison
`p^* K_* ≅ Sing_X(X × |K|)` becomes `i` followed by the constant sections
`K ⟶ Γ(Sing_X(X × |K|))`: `Γ_*(adj.homEquiv e) = i ≫ (constant sections)`, where
`adj.homEquiv e = η ≫ p_*(e)` for the unit `η` of `adj`. -/
theorem paracompactConstantSheafIso_spec (X : Type u) [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X]
    {pStar : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})}
    (adj : SSet.mapHomotopyCategory pStar ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u}))
    (K : SSet.{u}) [K.KanComplex]
    (K_pt : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (i : HomotopyCategory.mk (sheafValue K_pt ⊤) ≅ HomotopyCategory.mk (spaces.ofKan (KanCat.of K))) :
    (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u})).map
        (adj.homEquiv (HomotopyCategory.mk K_pt) (HomotopyCategory.mk (relativeSingularSheaf (trivialRealizationOver (TopCat.of X) K)))
          (paracompactConstantSheafIso X adj K K_pt i).hom) =
      (pointSheafGlobalSectionsIso K K_pt i).hom ≫ constantSectionsDirectImageHom X K := by
  have := isEquivalence_mapHomotopyCategory_sheafGlobalSections_punit.{u}
  change (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u})).map
    (adj.homEquiv (HomotopyCategory.mk K_pt) (HomotopyCategory.mk (relativeSingularSheaf (trivialRealizationOver (TopCat.of X) K)))
      (paracompactConstantSheafComparison X adj K K_pt i)) = _
  rw [paracompactConstantSheafComparison, Equiv.apply_symm_apply, Functor.map_preimage]

/-- **Uniqueness of the comparison.** A morphism `p^* K_* ⟶ Sing_X(X × |K|)` satisfying the
characterizing equation of `paracompactConstantSheafIso_spec` is the comparison. -/
theorem eq_paracompactConstantSheafIso_hom (X : Type u) [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X]
    {pStar : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})}
    (adj : SSet.mapHomotopyCategory pStar ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u}))
    (K : SSet.{u}) [K.KanComplex]
    (K_pt : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (i : HomotopyCategory.mk (sheafValue K_pt ⊤) ≅ HomotopyCategory.mk (spaces.ofKan (KanCat.of K)))
    (e : HomotopyCategory.mk (pStar.app (Opposite.op ⦋0⦌) K_pt) ⟶
      HomotopyCategory.mk (relativeSingularSheaf (trivialRealizationOver (TopCat.of X) K)))
    (he : (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u})).map
        (adj.homEquiv (HomotopyCategory.mk K_pt) (HomotopyCategory.mk (relativeSingularSheaf (trivialRealizationOver (TopCat.of X) K))) e) =
      (pointSheafGlobalSectionsIso K K_pt i).hom ≫ constantSectionsDirectImageHom X K) :
    e = (paracompactConstantSheafIso X adj K K_pt i).hom := by
  have := isEquivalence_mapHomotopyCategory_sheafGlobalSections_punit.{u}
  apply (adj.homEquiv (HomotopyCategory.mk K_pt) (HomotopyCategory.mk (relativeSingularSheaf (trivialRealizationOver (TopCat.of X) K)))).injective
  apply (SSet.mapHomotopyCategory
    (sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u})).map_injective
  rw [he, paracompactConstantSheafIso_spec]

/-- **HTT Theorem 7.1.0.1.** Let `X` be a paracompact Hausdorff space, `p : X ⟶ *`,
`adj : p^* ⊣ p_*` a specified adjunction on homotopy categories for a left adjoint `p^*` of
`p_* = sheafDirectImage p 𝒮`, `K` a Kan complex, and `K_*` a point sheaf with a specified
identification `i : K_*(⊤) ≅ K`. Then `φ : [X, |K|] ≃ π₀((p_* p^* K_*)(⊤))` is the bijection
`homotopyClassesEquivPi0RelativeSingular` followed by `π₀ Γ` of the inverse of the comparison
`paracompactConstantSheafIso X adj K K_pt i`, which is characterized by
`paracompactConstantSheafIso_spec` (adjoint to `i` followed by the constant sections
`σ ↦ ((x, t) ↦ (x, |σ|(t)))`). -/
@[expose] def paracompact_constantSheaf_equiv (X : Type u) [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X]
    {pStar : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})}
    (adj : SSet.mapHomotopyCategory pStar ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u}))
    (K : SSet.{u}) [K.KanComplex]
    (K_pt : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (i : HomotopyCategory.mk (sheafValue K_pt ⊤) ≅ HomotopyCategory.mk (spaces.ofKan (KanCat.of K))) :
    ContinuousMapHomotopyClasses X |K| ≃
      π₀ (sheafSections
        ((sheafDirectImage (projectionToPoint X) spaces.{u}).app (Opposite.op ⦋0⦌)
          (pStar.app (Opposite.op ⦋0⦌) K_pt)) ⊤) :=
  (homotopyClassesEquivOfIso X K (paracompactConstantSheafIso X adj K K_pt i)).trans
    (Equiv.cast (congrArg π₀
      (sheafSections_sheafDirectImage_projectionToPoint_top X _).symm))

/-- `paracompact_constantSheaf_equiv` unfolds to `homotopyClassesEquivOfIso` at the comparison. -/
theorem paracompact_constantSheaf_equiv_eq (X : Type u) [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X]
    {pStar : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})}
    (adj : SSet.mapHomotopyCategory pStar ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u}))
    (K : SSet.{u}) [K.KanComplex]
    (K_pt : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (i : HomotopyCategory.mk (sheafValue K_pt ⊤) ≅ HomotopyCategory.mk (spaces.ofKan (KanCat.of K))) :
    paracompact_constantSheaf_equiv X adj K K_pt i =
      (homotopyClassesEquivOfIso X K (paracompactConstantSheafIso X adj K K_pt i)).trans
        (Equiv.cast (congrArg π₀
          (sheafSections_sheafDirectImage_projectionToPoint_top X _).symm)) :=
  rfl

/-- **HTT Theorem 7.1.0.1, existence form.** For a paracompact Hausdorff space `X`, any left
adjoint `p^*` of `p_*`, any Kan complex `K` and any point sheaf `K_*` whose value is equivalent to
`K`, the sets `[X, |K|]` and `π₀((p_* p^* K_*)(⊤))` are in bijection. This forgets the specified
bijection `paracompact_constantSheaf_equiv`, which depends on the chosen adjunction and
identification. -/
theorem paracompact_constantSheaf_bijection (X : Type u) [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X]
    {pStar : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})}
    (hpStar : IsQuasicategoryLeftAdjoint pStar
      (sheafDirectImage (projectionToPoint X) spaces.{u}))
    (K : SSet.{u}) [K.KanComplex]
    (K_pt : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (hK : Nonempty (HomotopyCategory.mk (sheafValue K_pt ⊤) ≅
      HomotopyCategory.mk (spaces.ofKan (KanCat.of K)))) :
    Nonempty (ContinuousMapHomotopyClasses X |K| ≃
      π₀ (sheafSections
        ((sheafDirectImage (projectionToPoint X) spaces.{u}).app (Opposite.op ⦋0⦌)
          (pStar.app (Opposite.op ⦋0⦌) K_pt)) ⊤)) := by
  obtain ⟨adj⟩ := hpStar.nonempty_adjunction
  obtain ⟨i⟩ := hK
  exact ⟨paracompact_constantSheaf_equiv X adj K K_pt i⟩

end MainTheorem

end

end HigherToposTheory
