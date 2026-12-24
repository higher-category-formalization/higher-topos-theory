module

public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
public import HigherToposTheory.Chapter5.TruncatedPresheaves
import all HigherToposTheory.Chapter5.ExponentialAdjunctions
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.ConnectiveProductMorphisms
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.LeftExactLocalizations.RightImageUnit
import HigherToposTheory.Chapter6.LocalizationPrecomposition
import HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.InfinityToposTruncationConnectivity
import LeanFormalizations.Quasicategories.FunctionSpaceVertices
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits

/-!
# The truncation functor of `P_Σ(C)`

[HTT Remark 5.5.8.26](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=533), April 2017, printed
p. 515. Let `C` be a small ∞-category, let `n ≥ -2`, and let `τ : 𝒮 ⟶ 𝒮` be the truncation functor
of spaces: a left adjoint of the inclusion of the `n`-truncated spaces, followed by this inclusion.
It exists by `IsInfinityTopos.isReflectiveSubcategory_truncated`.

* `preservesFiniteProductCones_spacesTruncation`: `τ` preserves finite products.
* `productPreservingPostcomposition`: composition with `τ`, as a functor from `P_Σ(C)` to `P_Σ(C)`.
* `isLocalizationEndofunctor_productPreservingTruncation`: this is a localization functor.
* `essentialImageProperty_productPreservingTruncation`: its essential image consists of the
  `n`-truncated objects of `P_Σ(C)`. By `isTruncatedObject_productPreservingPresheaves_iff` these
  are the functors with `n`-truncated values.
* `exists_leftAdjoint_truncatedObjects_productPreservingPresheaves`: so composition with `τ` is the
  truncation functor of `P_Σ(C)`, the left adjoint of the inclusion of the `n`-truncated objects.

HTT assumes that `C` has finite coproducts. This is not needed.

## Proofs

Let `∏ xₐ` be a finite product of spaces. The morphisms `xₐ ⟶ τ xₐ` are `(n + 1)`-connective, so
their product `∏ xₐ ⟶ ∏ τ xₐ` is `(n + 1)`-connective. Its target is `n`-truncated, so it is an
`n`-truncation of `∏ xₐ`.

The second part holds for every localization functor `T : 𝒮 ⟶ 𝒮` which preserves finite products
(`isLocalizationEndofunctor_productPreservingPostcomposition`). The unit `𝟙 ⟶ T` induces a
transformation `F ⟶ T ∘ F`, and the criterion of HTT Proposition 5.2.7.4 can be checked on values.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom
  simplicialHomotopyOfCylinder)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Localization morphisms and units -/

section Units

variable {X : SSet.{u}} [X.Quasicategory]

/-- Two localizations of the same object are equivalent under this object. -/
private theorem isIso_of_homMk_comp {P : ObjectProperty X.HomotopyCategory} {x t t' : X _⦋0⦌}
    {τ : Edge x t} {τ' : Edge x t'}
    (h : IsLocalizationMorphism P (SSet.yonedaEquiv.symm τ.edge))
    (h' : IsLocalizationMorphism P (SSet.yonedaEquiv.symm τ'.edge))
    {χ : HomotopyCategory.mk t ⟶ HomotopyCategory.mk t'} (hχ : homMk τ ≫ χ = homMk τ') :
    IsIso χ := by
  have ht := ((isLocalizationMorphism_iff_forall_isIso_nativePrecomposition P τ).1 h).1
  have ht' := ((isLocalizationMorphism_iff_forall_isIso_nativePrecomposition P τ').1 h').1
  obtain ⟨b, hb⟩ := (h'.bijective_homMk_comp ht).2 (homMk τ)
  dsimp only at hb
  refine ⟨b, (h.bijective_homMk_comp ht).1 ?_, (h'.bijective_homMk_comp ht').1 ?_⟩
  · dsimp only
    rw [← Category.assoc, hχ, hb, Category.comp_id]
  · dsimp only
    rw [← Category.assoc, hb, hχ, Category.comp_id]

/-- A localization morphism is an equivalence if its source is already local. -/
private theorem isIso_homMk_of_mem {P : ObjectProperty X.HomotopyCategory} {x t : X _⦋0⦌}
    {τ : Edge x t} (h : IsLocalizationMorphism P (SSet.yonedaEquiv.symm τ.edge))
    (hx : P (HomotopyCategory.mk x)) : IsIso (homMk τ) := by
  have ht := ((isLocalizationMorphism_iff_forall_isIso_nativePrecomposition P τ).1 h).1
  obtain ⟨b, hb⟩ := (h.bijective_homMk_comp hx).2 (𝟙 _)
  dsimp only at hb
  refine ⟨b, hb, (h.bijective_homMk_comp ht).1 ?_⟩
  dsimp only
  rw [← Category.assoc, hb, Category.comp_id, Category.id_comp]

omit [X.Quasicategory] in
/-- Naturality of a transformation from the identity in the homotopy category. -/
private theorem homMk_comp_app {T : X ⟶ X} (η : LocalizationUnit T) {x y : X _⦋0⦌} (e : Edge x y) :
    homMk e ≫ homMk (η.app y) = homMk (η.app x) ≫ homMk (e.map T) :=
  (HomotopyCategory.homMk_comp_homMk (e₀₁ := e.map (𝟙 X))
    (Edge.CompStruct.ofSimplicialObjectHomotopy η.toSimplicialObjectHomotopy e)).trans
      (HomotopyCategory.homMk_comp_homMk
        (Edge.CompStruct.ofSimplicialObjectHomotopy' η.toSimplicialObjectHomotopy e)).symm

/-- The composite of the inclusion of a reflective subcategory with its left adjoint is a
localization functor. -/
theorem isLocalizationEndofunctor_of_leftAdjoint_fullSubcategory
    {P : ObjectProperty X.HomotopyCategory} {L : X ⟶ (fullSubcategory X P : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory X P).ι) :
    IsLocalizationEndofunctor (L ≫ (fullSubcategory X P).ι) :=
  ⟨_, inferInstance, L, _, hL, isFullyFaithful_fullSubcategory_ι P, NaturallyEquivalent.refl _⟩

/-- The essential image of the reflection onto a full subcategory which is closed under
equivalences consists of the objects of this subcategory. -/
theorem essentialImageProperty_of_leftAdjoint_fullSubcategory
    {P : ObjectProperty X.HomotopyCategory} [P.IsClosedUnderIsomorphisms]
    {L : X ⟶ (fullSubcategory X P : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory X P).ι) :
    essentialImageProperty (L ≫ (fullSubcategory X P).ι) = P := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hL
  ext x
  induction x using HomotopyCategory.rec with | mk x => ?_
  constructor
  · rintro ⟨y, ⟨i⟩⟩
    induction y using HomotopyCategory.rec with | mk y => ?_
    exact P.prop_of_iso i ((mem_fullSubcategory_obj_zero P _).1 (L.app (op ⦋0⦌) y).property)
  · intro hx
    obtain ⟨h⟩ := AdjunctionUnitTransformation.component_invStruct_at_right_image η hη
      (isFullyFaithful_fullSubcategory_ι P) ⟨x, (mem_fullSubcategory_obj_zero P x).2 hx⟩
    have : IsIso (homMk (η.component x)) := (isIso_homMk_iff_nonempty_invStruct _).2 ⟨h⟩
    exact ⟨HomotopyCategory.mk x, ⟨(asIso (homMk (η.component x))).symm⟩⟩

end Units

/-! ### Truncations and finite products -/

section Products

variable {X : SSet.{u + 1}} [X.Quasicategory]

/-- In an ∞-topos, a localization functor onto the `n`-truncated objects preserves finite
products. -/
private theorem preservesFiniteProductCones_of_localizationUnit (hX : IsInfinityTopos.{u, u + 1} X)
    {n : ℤ} (hn : -2 ≤ n) {T : X ⟶ X} (η : LocalizationUnit T) (hη : ∀ x, IsLocalizationMorphism
      (truncatedObjectProperty n X) (SSet.yonedaEquiv.symm (η.app x).edge)) :
    PreservesFiniteProductCones T := by
  intro A _ q hq
  have hC := hX.connectivityAmbient
  have : (nerve (Discrete A)).Finite := SSet.finite_of_iso (discreteNerveIsoCoproduct A).symm
  have hT (x : X _⦋0⦌) : IsTruncatedObject n (T.app (op ⦋0⦌) x) :=
    ((isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ _).1 (hη x)).1
  -- Compare `q ≫ T` with a limit cone `q'` on the same family.
  obtain ⟨q', hq'q, hq'⟩ := hC.exists_isLimitDiagram _ (simplicialJoinInr _ _ ≫ q ≫ T)
  let x (a : A) : X _⦋0⦌ := (simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (discreteVertex a)
  have hval (a : A) : T.app (op ⦋0⦌) (x a) =
      (simplicialJoinInr _ _ ≫ q').app (op ⦋0⦌) (discreteVertex a) := by
    rw [hq'q]
    rfl
  have ht : IsTruncatedObject n (limitConeApex q') := by
    refine hq'.isTruncatedObject fun v ↦ ?_
    rw [hq'q]
    exact hT _
  refine isLimitDiagram_of_isIso_comparison hq' hq'q fun χ hχ ↦ ?_
  let y := limitConeApex q
  obtain ⟨g, hg⟩ : ∃ g : Edge y (limitConeApex q'), homMk g = homMk (η.app y) ≫ χ :=
    exists_edge_of_homotopyCategory_hom (homMk (η.app y) ≫ χ)
  -- The morphism `∏ xₐ ⟶ ∏ T xₐ` is a product of `(n + 1)`-connective morphisms.
  have hcon : IsNConnective (connectivityDegreeOfInt (n + 1)) g := by
    refine hC.isNConnective_map_of_isProductDiagram hq hq'
      (fun a ↦ (η.app (x a)).ofEq rfl (hval a)) (fun a ↦ ?_) fun a ↦ ?_
    · exact (isNConnective_iff_of_edge_eq rfl _).1
        (hX.isNConnective_of_isLocalizationMorphism hn (hη (x a)))
    · have key {z : X _⦋0⦌} (hz : T.app (op ⦋0⦌) (x a) = z) (l : Edge (limitConeApex q') z)
          (hl : l.edge = (limitConeLeg q' (discreteVertex a)).edge) : homMk g ≫ homMk l =
            homMk (limitConeLeg q (discreteVertex a)) ≫ homMk ((η.app (x a)).ofEq rfl hz) := by
        subst hz
        have hl' := (hχ _ l hl).trans (homMk_limitConeLeg_comp q T (discreteVertex a))
        exact (congrArg (· ≫ homMk l) hg).trans ((Category.assoc _ _ _).trans
          ((congrArg (homMk (η.app y) ≫ ·) hl').trans
            (homMk_comp_app η (limitConeLeg q (discreteVertex a))).symm))
      exact key (hval a) _ rfl
  exact isIso_of_homMk_comp (hη y)
    ((isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ g).2
      ⟨ht, fun _ hz ↦ hC.isIso_nativePrecomposition g hcon hz⟩) hg.symm

instance isClosedUnderIsomorphisms_truncatedObjectProperty {X : SSet.{u}} [X.Quasicategory]
    (n : ℤ) : (truncatedObjectProperty n X).IsClosedUnderIsomorphisms where
  of_iso {x y} i hx := by
    induction x using HomotopyCategory.rec with | mk x => ?_
    induction y using HomotopyCategory.rec with | mk y => ?_
    exact (isTruncatedObject_iff_of_iso i n).1 hx

/-- **Truncation of spaces preserves finite products.** Let `n ≥ -2`, and let `τ` be a left adjoint
of the inclusion of the `n`-truncated spaces into the ∞-category `𝒮` of spaces. Then `τ`, as a
functor from `𝒮` to `𝒮`, preserves finite products. -/
theorem preservesFiniteProductCones_spacesTruncation {n : ℤ} (hn : -2 ≤ n)
    {τ : spaces.{u} ⟶ (truncatedObjects n spaces.{u} : SSet.{u + 1})}
    (hτ : IsQuasicategoryLeftAdjoint τ (truncatedObjects n spaces.{u}).ι) :
    PreservesFiniteProductCones (τ ≫ (truncatedObjects n spaces.{u}).ι) := by
  obtain ⟨η, hη⟩ := ((localizationUnitCriterion _).out 1 3).1
    (isLocalizationEndofunctor_of_leftAdjoint_fullSubcategory hτ)
  refine preservesFiniteProductCones_of_localizationUnit isInfinityTopos_spaces hn η fun x ↦ ?_
  have h := η.isLocalizationMorphism_app hη x
  rwa [essentialImageProperty_of_leftAdjoint_fullSubcategory hτ] at h

end Products

/-! ### Composition with a localization functor of spaces -/

section Composition

private theorem ι₀_whiskerRight {A B : SSet.{u}} (f : A ⟶ B) :
    SSet.ι₀ ≫ f ▷ (Δ[1] : SSet.{u}) = f ≫ SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]

private theorem ι₁_whiskerRight {A B : SSet.{u}} (f : A ⟶ B) :
    SSet.ι₁ ≫ f ▷ (Δ[1] : SSet.{u}) = f ≫ SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]

variable {C : SSet.{u}} {T : spaces.{u} ⟶ spaces.{u}}

/-- Let `T` be a functor from spaces to spaces which preserves finite products. If the presheaf `F`
preserves finite products, then so does `F ≫ T`. -/
theorem productPreservingPresheafObjects_postcomp (hT : PreservesFiniteProductCones T)
    {F : (printedPresheaves C) _⦋0⦌} (hF : productPreservingPresheafObjects C (.mk F)) :
    productPreservingPresheafObjects C (.mk (((ihom _).map T).app (op ⦋0⦌) F)) := by
  obtain ⟨F, rfl⟩ := (functionSpaceVertexEquiv _ _).surjective F
  rw [functionSpaceVertexEquiv_post]
  rw [productPreservingPresheafObjects_mk] at hF ⊢
  exact fun A _ q hq ↦ hT A _ (hF A q hq)

variable (C) in
/-- Let `T` be a functor from spaces to spaces which preserves finite products. Composition with `T`
is a functor from `P_Σ(C)` to `P_Σ(C)`. -/
@[expose]
def productPreservingPostcomposition (hT : PreservesFiniteProductCones T) :
    (productPreservingPresheaves C : SSet.{u + 1}) ⟶
      (productPreservingPresheaves C : SSet.{u + 1}) :=
  Subcomplex.lift ((productPreservingPresheaves C).ι ≫ (ihom _).map T)
    (range_le_fullSubcategory_of_vertices _ _ fun F ↦
      productPreservingPresheafObjects_postcomp hT
        ((mem_fullSubcategory_obj_zero _ _).1 F.property))

/-- The composite of `productPreservingPostcomposition` with the inclusion into all presheaves. -/
@[reassoc (attr := simp)]
theorem productPreservingPostcomposition_ι (hT : PreservesFiniteProductCones T) :
    productPreservingPostcomposition C hT ≫ (productPreservingPresheaves C).ι =
      (productPreservingPresheaves C).ι ≫ (ihom _).map T :=
  Subcomplex.lift_ι _ _

/-- The value of the presheaf `T ∘ F` at `c` is `T (F c)`. -/
theorem productPreservingPostcomposition_value (hT : PreservesFiniteProductCones T)
    (F : (productPreservingPresheaves C : SSet.{u + 1}) _⦋0⦌) (c : C _⦋0⦌) :
    (evalAtVertex (printedYonedaEvaluationVertex c) spaces.{u}).app (op ⦋0⦌)
        ((productPreservingPostcomposition C hT).app (op ⦋0⦌) F).val =
      T.app (op ⦋0⦌) ((evalAtVertex (printedYonedaEvaluationVertex c) spaces.{u}).app (op ⦋0⦌)
        F.val) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    (ihom_map_comp_evalAtVertex (printedYonedaEvaluationVertex c) T) (op ⦋0⦌)) F.val

/-- A localization unit of `T` induces a transformation from the identity of `P_Σ(C)` to
composition with `T`, whose value at `c` is the one of `T`. -/
private theorem exists_localizationUnit (hT : PreservesFiniteProductCones T)
    (η : LocalizationUnit T) :
    ∃ η' : LocalizationUnit (productPreservingPostcomposition C hT),
      ∀ (F : (productPreservingPresheaves C : SSet.{u + 1}) _⦋0⦌)
        (x : ((SSet.uliftFunctor.{u + 1, u}).obj C.op) _⦋0⦌),
        (((η'.app F).map (productPreservingPresheaves C).ι).map (evalAtVertex x spaces.{u})).edge =
          (η.app ((evalAtVertex x spaces.{u}).app (op ⦋0⦌) F.val)).edge := by
  let W := (SSet.uliftFunctor.{u + 1, u}).obj C.op
  let i := (productPreservingPresheaves C).ι
  let K := i ▷ (Δ[1] : SSet.{u + 1}) ≫ (simplicialHomotopyPostcompose W η).h
  have h₀ : SSet.ι₀ ≫ K = 𝟙 _ ≫ i := by
    dsimp only [K]
    rw [← Category.assoc, ι₀_whiskerRight, Category.assoc, (simplicialHomotopyPostcompose W η).h₀]
    exact (congrArg (i ≫ ·) ((ihom W).map_id _)).trans
      ((Category.comp_id i).trans (Category.id_comp i).symm)
  have h₁ : SSet.ι₁ ≫ K = productPreservingPostcomposition C hT ≫ i := by
    dsimp only [K]
    rw [← Category.assoc, ι₁_whiskerRight, Category.assoc, (simplicialHomotopyPostcompose W η).h₁]
    exact (productPreservingPostcomposition_ι hT).symm
  obtain ⟨K', hK', hK'₀, hK'₁⟩ := SliceClassification.exists_cylinder_lift ⟨_, rfl⟩ K _ _ h₀ h₁
  refine ⟨simplicialHomotopyOfCylinder K' hK'₀ hK'₁, fun F x ↦ ?_⟩
  refine component_map_edge (simplicialHomotopyOfCylinder K' hK'₀ hK'₁) η
    (q := i ≫ evalAtVertex x _) (r := i ≫ evalAtVertex x _) ?_ F
  change K' ≫ i ≫ _ = _
  rw [← Category.assoc, hK', Category.assoc, postcompose_h_evalAtVertex, comp_whiskerRight,
    Category.assoc]

/-- Equivalences in `P_Σ(C)` are detected on values. -/
private theorem isIso_homMk_of_values {F G : (productPreservingPresheaves C : SSet.{u + 1}) _⦋0⦌}
    (e : Edge F G) (h : ∀ x : ((SSet.uliftFunctor.{u + 1, u}).obj C.op) _⦋0⦌,
      IsIso (homMk ((e.map (productPreservingPresheaves C).ι).map (evalAtVertex x spaces.{u})))) :
    IsIso (homMk e) := by
  let : (printedPresheaves C).Quasicategory := quasicategory_ihom _ _
  refine SliceClassification.isIso_homMk_of_fullSubcategory_ι ⟨_, rfl⟩ e ?_
  exact (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff _).2 h

/-- **HTT Remark 5.5.8.26, localizations.** Let `T` be a localization functor from spaces to spaces
which preserves finite products. Then composition with `T` is a localization functor from `P_Σ(C)`
to `P_Σ(C)`. -/
theorem isLocalizationEndofunctor_productPreservingPostcomposition
    (hL : IsLocalizationEndofunctor T) (hT : PreservesFiniteProductCones T) :
    IsLocalizationEndofunctor (productPreservingPostcomposition C hT) := by
  let : (printedPresheaves C).Quasicategory := quasicategory_ihom _ _
  obtain ⟨η, hη⟩ := ((localizationUnitCriterion T).out 1 3).1 hL
  obtain ⟨η', h⟩ := exists_localizationUnit (C := C) hT η
  suffices key : η'.HasInvertibleWhiskerings by
    have h₁₃ := (localizationUnitCriterion (productPreservingPostcomposition C hT)).out 1 3
    exact h₁₃.2 ⟨η', key⟩
  refine fun F ↦ ⟨isIso_homMk_of_values _ fun x ↦ ?_, isIso_homMk_of_values _ fun x ↦ ?_⟩
  · refine isIso_homMk_of_edge_eq _ _ ?_ (hη ((evalAtVertex x spaces.{u}).app (op ⦋0⦌) F.val)).1
    exact (congrArg (T.app (op ⦋1⦌)) (h F x)).symm
  · exact isIso_homMk_of_edge_eq _ _ (h _ x).symm
      (hη ((evalAtVertex x spaces.{u}).app (op ⦋0⦌) F.val)).2

/-- The essential image of composition with `T` consists of the objects of `P_Σ(C)` with values in
the essential image of `T`. -/
theorem essentialImageProperty_productPreservingPostcomposition_iff
    (hL : IsLocalizationEndofunctor T) (hT : PreservesFiniteProductCones T)
    (F : (productPreservingPresheaves C : SSet.{u + 1}) _⦋0⦌) :
    essentialImageProperty (productPreservingPostcomposition C hT) (.mk F) ↔
      ∀ c : C _⦋0⦌, essentialImageProperty T (.mk
        ((evalAtVertex (printedYonedaEvaluationVertex c) spaces.{u}).app (op ⦋0⦌) F.val)) := by
  let : (printedPresheaves C).Quasicategory := quasicategory_ihom _ _
  constructor
  · rintro ⟨G, ⟨i⟩⟩ c
    induction G using HomotopyCategory.rec with | mk G => ?_
    refine ⟨.mk ((evalAtVertex (printedYonedaEvaluationVertex c) spaces.{u}).app (op ⦋0⦌) G.val),
      ⟨?_⟩⟩
    exact (mapHomotopyCategory ((productPreservingPresheaves C).ι ≫
      evalAtVertex (printedYonedaEvaluationVertex c) spaces.{u})).mapIso i
  · intro hF
    obtain ⟨η, hη⟩ := ((localizationUnitCriterion T).out 1 3).1 hL
    obtain ⟨η', h⟩ := exists_localizationUnit (C := C) hT η
    have : IsIso (homMk (η'.app F)) := isIso_homMk_of_values _ fun x ↦ by
      obtain ⟨c, rfl⟩ : ∃ c, printedYonedaEvaluationVertex c = x := ⟨opObjEquiv x.down, rfl⟩
      exact isIso_homMk_of_edge_eq _ _ (h F _).symm
        (isIso_homMk_of_mem (η.isLocalizationMorphism_app hη _) (hF c))
    exact ⟨.mk F, ⟨(asIso (homMk (η'.app F))).symm⟩⟩

end Composition

/-! ### The truncation functor of `P_Σ(C)` -/

section Truncation

variable (C : SSet.{u}) {n : ℤ}
  {τ : spaces.{u} ⟶ (truncatedObjects n spaces.{u} : SSet.{u + 1})}

/-- **HTT Remark 5.5.8.26.** Let `n ≥ -2`, and let `τ : 𝒮 ⟶ 𝒮` be the truncation functor.
Composition with `τ` is a localization functor from `P_Σ(C)` to `P_Σ(C)`. -/
theorem isLocalizationEndofunctor_productPreservingTruncation (hn : -2 ≤ n)
    (hτ : IsQuasicategoryLeftAdjoint τ (truncatedObjects n spaces.{u}).ι) :
    IsLocalizationEndofunctor (productPreservingPostcomposition C
      (preservesFiniteProductCones_spacesTruncation hn hτ)) :=
  isLocalizationEndofunctor_productPreservingPostcomposition
    (isLocalizationEndofunctor_of_leftAdjoint_fullSubcategory hτ) _

/-- **HTT Remark 5.5.8.26.** The essential image of composition with the truncation functor of
spaces consists of the `n`-truncated objects of `P_Σ(C)`. -/
theorem essentialImageProperty_productPreservingTruncation [C.Quasicategory] (hn : -2 ≤ n)
    (hτ : IsQuasicategoryLeftAdjoint τ (truncatedObjects n spaces.{u}).ι) :
    essentialImageProperty (productPreservingPostcomposition C
      (preservesFiniteProductCones_spacesTruncation hn hτ)) =
        truncatedObjectProperty n (productPreservingPresheaves C : SSet.{u + 1}) := by
  ext F
  induction F using HomotopyCategory.rec with | mk F => ?_
  rw [essentialImageProperty_productPreservingPostcomposition_iff
    (isLocalizationEndofunctor_of_leftAdjoint_fullSubcategory hτ),
    essentialImageProperty_of_leftAdjoint_fullSubcategory hτ]
  exact (isTruncatedObject_productPreservingPresheaves_iff F n).symm

/-- **HTT Remark 5.5.8.26, the truncation functor.** Let `n ≥ -2`. The inclusion of the
`n`-truncated objects of `P_Σ(C)` has a left adjoint `τ'`, and `τ'`, as a functor from `P_Σ(C)` to
`P_Σ(C)`, is composition with the truncation functor `τ` of spaces. -/
theorem exists_leftAdjoint_truncatedObjects_productPreservingPresheaves [C.Quasicategory]
    (hn : -2 ≤ n) (hτ : IsQuasicategoryLeftAdjoint τ (truncatedObjects n spaces.{u}).ι) :
    ∃ τ' : (productPreservingPresheaves C : SSet.{u + 1}) ⟶
        (truncatedObjects n (productPreservingPresheaves C : SSet.{u + 1}) : SSet.{u + 1}),
      IsQuasicategoryLeftAdjoint τ'
          (truncatedObjects n (productPreservingPresheaves C : SSet.{u + 1})).ι ∧
        τ' ≫ (truncatedObjects n (productPreservingPresheaves C : SSet.{u + 1})).ι =
          productPreservingPostcomposition C
            (preservesFiniteProductCones_spacesTruncation hn hτ) := by
  let : (printedPresheaves C).Quasicategory := quasicategory_ihom _ _
  have h := ((localizationUnitCriterion _).out 1 2).1
    (isLocalizationEndofunctor_productPreservingTruncation C hn hτ)
  rw [truncatedObjects, ← essentialImageProperty_productPreservingTruncation C hn hτ]
  exact ⟨_, h, toEssentialImage_ι _⟩

/-- For `n ≥ -2`, the `n`-truncated objects of `P_Σ(C)` form a reflective subcategory. -/
theorem isReflectiveSubcategory_truncated_productPreservingPresheaves [C.Quasicategory]
    (hn : -2 ≤ n) : IsReflectiveSubcategory
      (truncatedObjectProperty n (productPreservingPresheaves C : SSet.{u + 1})) := by
  obtain ⟨τ, hτ⟩ := isInfinityTopos_spaces.{u}.isReflectiveSubcategory_truncated hn
  obtain ⟨τ', hτ', -⟩ :=
    exists_leftAdjoint_truncatedObjects_productPreservingPresheaves C hn hτ
  exact ⟨τ', hτ'⟩

end Truncation

end

end HigherToposTheory
