module

import HigherToposTheory.Chapter7.ProductPreservingPresheafTruncation
import HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import HigherToposTheory.Chapter6.LocalizationPrecomposition
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter6.TruncatedPresheafColimits
import all HigherToposTheory.Chapter7.ClosedComplementSubtopos
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.InfinityToposTruncationConnectivity
import HigherToposTheory.Chapter7.LocalFillersHomotopyGroups
import HigherToposTheory.Chapter7.YonedaPathComponents
import Mathlib.CategoryTheory.FintypeCat

/-!
Examples for HTT Remark 5.5.8.26, for `n = -1`.

1. The `(-1)`-truncation of a space is contractible if the space is nonempty, and empty otherwise.
2. So the `(-1)`-truncation of an object `F` of `P_Σ(C)` has a contractible value at `c` exactly
   when `F(c)` is nonempty.
3. Let `C` be the category of finite sets, and let `F` be the presheaf represented by a set with two
   elements. All values of its `(-1)`-truncation are contractible, but `F` is not `(-1)`-truncated.
   So the truncation functor of `P_Σ(C)` is not equivalent to the identity.
-/

open CategoryTheory Opposite HigherToposTheory SSet SSet.HomotopyCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace ProductPreservingPresheafTruncationExamples

noncomputable section

variable {τ : spaces.{u} ⟶ (truncatedObjects (-1) spaces.{u} : SSet.{u + 1})}

/-- The `(-1)`-truncation of a space is final exactly when the space is nonempty. -/
theorem isFinal_truncation_iff
    (hτ : IsQuasicategoryLeftAdjoint τ (truncatedObjects (-1) spaces.{u}).ι)
    (x : spaces.{u} _⦋0⦌) :
    IsFinal spaces.{u} ((τ ≫ (truncatedObjects (-1) spaces.{u}).ι).app (op ⦋0⦌) x) ↔
      Nonempty ((spaces.vertexEquiv x).obj _⦋0⦌) := by
  have hL := isLocalizationEndofunctor_of_leftAdjoint_fullSubcategory hτ
  obtain ⟨η, hη⟩ := ((localizationUnitCriterion _).out 1 3).1 hL
  have hloc := η.isLocalizationMorphism_app hη x
  rw [essentialImageProperty_of_leftAdjoint_fullSubcategory hτ] at hloc
  rw [← nonempty_edge_onePointSpace_iff]
  constructor
  · intro h
    by_contra hx
    -- An empty space is `(-1)`-truncated, so it is equivalent to its truncation.
    have hx' : IsTruncatedObject (-1) x := by
      obtain ⟨X, rfl⟩ : ∃ X, spaces.ofKan X = x := ⟨_, spaces.ofKan_vertexEquiv x⟩
      have : X.obj.KanComplex := X.property
      rw [nonempty_edge_onePointSpace_iff] at hx
      exact (isTruncatedObject_spaces_iff (-1) X.obj).2 (isHomotopyTruncated_neg_one_iff.2
        (.inl (nonempty_isInitial_iff_isEmpty.2 (not_nonempty_iff.1 hx))))
    obtain ⟨s, -⟩ := (hloc.bijective_homMk_comp hx').2 (𝟙 _)
    obtain ⟨e, h₁, h₀⟩ := h.exists_hom (spaces.ofKan onePointSpace)
    exact hx (exists_edge_of_homotopyCategory_hom (homMk (SSet.Edge.mk e h₁ h₀) ≫ s)).nonempty
  · rintro ⟨e⟩
    refine isFinal_of_isTruncatedObject_neg_one
      ((isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ _).1 hloc).1 ?_
    rw [← nonempty_edge_onePointSpace_iff]
    exact (exists_edge_of_homotopyCategory_hom (homMk e ≫ homMk (η.app x))).nonempty

/-- The `(-1)`-truncation of an object `F` of `P_Σ(C)` has a contractible value at `c` exactly when
`F(c)` is nonempty. -/
theorem isFinal_value_truncation_iff {C : SSet.{u}}
    (hτ : IsQuasicategoryLeftAdjoint τ (truncatedObjects (-1) spaces.{u}).ι)
    (F : (productPreservingPresheaves C : SSet.{u + 1}) _⦋0⦌) (c : C _⦋0⦌) :
    IsFinal spaces.{u} ((evalAtVertex (printedYonedaEvaluationVertex c) spaces.{u}).app (op ⦋0⦌)
      ((productPreservingPostcomposition C (preservesFiniteProductCones_spacesTruncation
        (by decide) hτ)).app (op ⦋0⦌) F).val) ↔
      Nonempty ((spaces.vertexEquiv ((evalAtVertex (printedYonedaEvaluationVertex c)
        spaces.{u}).app (op ⦋0⦌) F.val)).obj _⦋0⦌) := by
  rw [productPreservingPostcomposition_value]
  exact isFinal_truncation_iff hτ _

/-- A fully faithful functor reflects `k`-truncated objects. -/
theorem isTruncatedObject_of_isFullyFaithful {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    {f : A ⟶ B} (hf : SimplicialMap.IsFullyFaithful f) {a : A _⦋0⦌} {k : ℤ}
    (h : IsTruncatedObject k (f.app (op ⦋0⦌) a)) : IsTruncatedObject k a := fun x ↦ by
  have e := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap
    f).1 hf x a
  have : (HigherToposTheory.rightMappingSpace x a).KanComplex :=
    HigherToposTheory.rightMappingSpace_kanComplex _ _
  have : (HigherToposTheory.rightMappingSpace (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) a)).KanComplex :=
    HigherToposTheory.rightMappingSpace_kanComplex _ _
  exact (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence e k).2 (h _)

/-- The object of `P_Σ(C)` represented by `c` is the usual representable presheaf. -/
theorem yoneda_val {C : SSet.{u}} [C.Quasicategory] (c : C _⦋0⦌) :
    ((productPreservingYoneda C).app (op ⦋0⦌) (ULift.up c)).val = printedYonedaVertex c :=
  congrArg (fun F : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ printedPresheaves C ↦
    F.app (op ⦋0⦌) (ULift.up c)) (productPreservingYoneda_ι C)

/-- If the presheaf represented by `c` is a `k`-truncated object of `P_Σ(C)`, then `c` is a
`k`-truncated object of `C`. -/
theorem isTruncatedObject_of_yoneda {C : SSet.{u}} [C.Quasicategory] {c : C _⦋0⦌} {k : ℤ}
    (h : IsTruncatedObject k ((productPreservingYoneda C).app (op ⦋0⦌) (ULift.up c))) :
    IsTruncatedObject k c := by
  let U := SSet.uliftFunctor.{u + 1, u}
  let : (U.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let : (printedPresheaves C).Quasicategory := quasicategory_ihom _ _
  have hP : IsTruncatedObject (C := printedPresheaves C) k (printedYonedaVertex c) := by
    rw [isTruncatedObject_productPreservingPresheaves_iff, yoneda_val] at h
    exact (isTruncatedObject_printedPresheaves_iff _ _).2 h
  exact (isTruncatedObject_uliftFunctor_iff c).1
    (isTruncatedObject_of_isFullyFaithful (printedYonedaEmbedding_isFullyFaithful C) hP)

/-- An object of a category which receives two different parallel morphisms does not represent a
`(-1)`-truncated object of `P_Σ`. -/
theorem not_isTruncatedObject_yoneda {D : Type u} [SmallCategory D] {c d : D} {f g : d ⟶ c}
    (hfg : f ≠ g) : ¬ IsTruncatedObject (-1) ((productPreservingYoneda (nerve D)).app (op ⦋0⦌)
      (ULift.up (nerveEquiv.symm c))) := by
  intro h
  have key := ClosedComplementSubtopos.homMk_eq_of_isTruncatedObject_neg_one
    (isTruncatedObject_of_yoneda h) (nerve.edgeMk f) (nerve.edgeMk g)
  have := congrArg (nerveHomotopyCategoryFunctor D).map key
  have h' := (nerveHomotopyCategoryFunctor_map_homMk (nerve.edgeMk f)).symm.trans
    (this.trans (nerveHomotopyCategoryFunctor_map_homMk (nerve.edgeMk g)))
  rw [nerve.homEquiv_edgeMk, nerve.homEquiv_edgeMk] at h'
  exact hfg h'

/-- The value at `d` of the presheaf represented by `c` is nonempty if there is a morphism from `d`
to `c`. -/
theorem nonempty_value_yoneda {C : SSet.{u}} [C.Quasicategory] {c d : C _⦋0⦌} (f : Edge d c) :
    Nonempty ((spaces.vertexEquiv ((evalAtVertex (printedYonedaEvaluationVertex d) spaces.{u}).app
      (op ⦋0⦌) ((productPreservingYoneda C).app (op ⦋0⦌) (ULift.up c)).val)).obj _⦋0⦌) := by
  let : (printedPresheaves C).Quasicategory := quasicategory_ihom _ _
  rw [yoneda_val]
  obtain ⟨Y⟩ := nonempty_corepresentableBy_printedYonedaVertex d
  let e : Edge (X := (SSet.uliftFunctor.{u + 1, u}).obj C) (ULift.up d) (ULift.up c) :=
    .mk (ULift.up f.edge) (congrArg ULift.up f.src_eq) (congrArg ULift.up f.tgt_eq)
  obtain ⟨v, -⟩ := π₀.mk_surjective (Y.homEquiv (homMk (e.map (printedYonedaEmbedding C))))
  exact ⟨v⟩

/-- Let `F` be the presheaf on finite sets represented by a set with two elements. All values of its
`(-1)`-truncation are contractible, and `F` is not equivalent to its `(-1)`-truncation. -/
theorem truncation_yoneda_twoElements
    (hτ : IsQuasicategoryLeftAdjoint τ (truncatedObjects (-1) spaces.{u}).ι) :
    let C := nerve FintypeCat.Skeleton.{u}
    let F := (productPreservingYoneda C).app (op ⦋0⦌)
      (ULift.up (nerveEquiv.symm (FintypeCat.Skeleton.mk 2)))
    let G := (productPreservingPostcomposition C (preservesFiniteProductCones_spacesTruncation
      (by decide) hτ)).app (op ⦋0⦌) F
    (∀ c : C _⦋0⦌, IsFinal spaces.{u}
      ((evalAtVertex (printedYonedaEvaluationVertex c) spaces.{u}).app (op ⦋0⦌) G.val)) ∧
      IsEmpty (HomotopyCategory.mk F ≅ HomotopyCategory.mk G) := by
  intro C F G
  refine ⟨fun c ↦ ?_, ⟨fun i ↦ ?_⟩⟩
  · obtain ⟨d, rfl⟩ := nerveEquiv.symm.surjective c
    exact (isFinal_value_truncation_iff hτ F _).2
      (nonempty_value_yoneda (nerve.edgeMk (y := FintypeCat.Skeleton.mk 2)
        fun _ ↦ ⟨(0 : Fin 2)⟩))
  · have hG : IsTruncatedObject (-1) G := by
      have h := essentialImageProperty_productPreservingTruncation C (by decide) hτ
      change truncatedObjectProperty (-1) _ (.mk G)
      rw [← h]
      exact ⟨.mk F, ⟨Iso.refl _⟩⟩
    refine not_isTruncatedObject_yoneda (D := FintypeCat.Skeleton.{u})
      (c := FintypeCat.Skeleton.mk 2) (d := FintypeCat.Skeleton.mk 1)
      (f := fun _ ↦ ⟨(0 : Fin 2)⟩) (g := fun _ ↦ ⟨(1 : Fin 2)⟩) (fun h ↦ ?_)
      ((isTruncatedObject_iff_of_iso i (-1)).2 hG)
    exact absurd (congrArg ULift.down (congrFun h ⟨(0 : Fin 1)⟩)) (by decide)

/-- The truncation functor used above exists. -/
example : ∃ τ : spaces.{u} ⟶ (truncatedObjects (-1) spaces.{u} : SSet.{u + 1}),
    IsQuasicategoryLeftAdjoint τ (truncatedObjects (-1) spaces.{u}).ι :=
  isInfinityTopos_spaces.isReflectiveSubcategory_truncated (by decide)

end

end ProductPreservingPresheafTruncationExamples
