module

import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter6.ProductInfinityTopos
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter7.CellLikeShapeEquivalence
import HigherToposTheory.Chapter7.ContractibleSpaceShape
import HigherToposTheory.Chapter7.CoveringDimensionSpheres

/-!
# Examples for cell-like geometric morphisms and shape equivalences

This file provides concrete positive and negative witnesses for
`HigherToposTheory.Chapter7.CellLikeShapeEquivalence` (HTT Remark 7.3.6.3):

* **Positive witness 1 (topological cell-like map):** the projection
  `squareProjection : ULift (I × I) ⟶ ULift I` induces a cell-like geometric morphism between
  sheaf ∞-topoi whose inverse image is fully faithful. The general-∞-topos theorem shows that
  `sheafGeometricMorphism squareProjection` is a shape equivalence, every unit-induced
  `shapeComparison` is an equivalence in `Fun(𝒮, 𝒮)` (and its opposite is an isomorphism in
  `hFun(𝒮, 𝒮)ᵒᵖ`), and the trivial shape of `I` transfers to `I × I`.
* **Positive witness 2 (general ∞-topoi):** the identity geometric morphism on `𝒮` has trivial
  shape and is a shape equivalence.
* **Negative witness 1 (`S⁰ / Bool ⟶ ∗` as a general geometric morphism of ∞-topoi):** the
  geometric morphism `boolToPoint : ∏_{Bool} 𝒮 ⟶ 𝒮` (whose inverse image is the diagonal
  `Δ : 𝒮 ⟶ 𝒮 × 𝒮`) fails to have fully faithful inverse image; every unit transformation fails to
  be an equivalence, `boolToPoint` is not a shape equivalence, and the shape of `∏_{Bool} 𝒮` is
  not homotopic to the shape of `𝒮`.
* **Negative witness 2 (`∅ ⟶ ∗` for topological sheaf ∞-topoi):** the unique map from the empty
  space to a point fails to have fully faithful inverse image, fails to be a shape equivalence,
  and has non-homotopic shapes.
-/

open CategoryTheory Limits Opposite SSet TopologicalSpace
open HigherToposTheory
open HigherToposTheory.CellLikeShapeEquivalence
open HigherToposTheory.EquivalenceCylinderBoundaryReduction (IsEquivalenceCylinder)
open HigherToposTheory.PresheafAmbient (PreservesSmallColimits)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial unitInterval

namespace Examples.CellLikeShapeEquivalence

noncomputable section

/-! ### Positive witness 1: projection of the unit square `I × I ⟶ I` -/

/-- The projection of the unit square onto its first factor, lifted to `Type 1`. -/
abbrev squareProjection : C(ULift.{1} (I × I), ULift.{1} I) :=
  uliftContinuousMap (.fst : C(I × I, I))

theorem isFullyFaithful_sheafPullback_squareProjection :
    SimplicialMap.IsFullyFaithful (sheafPullback squareProjection) :=
  isFullyFaithful_sheafPullback_fst hasCoveringDimLE_one_unitInterval
    hasTrivialSheafShape_unitInterval

/-- `squareProjection` induces a shape equivalence of ∞-topoi (HTT Remark 7.3.6.3). -/
example : IsShapeEquivalence (sheafGeometricMorphism squareProjection)
    (sheafGlobalSectionsGeometricMorphism (ULift.{1} I)) :=
  isShapeEquivalence_sheafGeometricMorphism_of_isFullyFaithful squareProjection
    isFullyFaithful_sheafPullback_squareProjection

/-- For every unit transformation of `squareProjection^* ⊣ squareProjection_*`, the induced shape
comparison is an equivalence in `Fun(𝒮, 𝒮)` and its opposite is an isomorphism in
`hFun(𝒮, 𝒮)ᵒᵖ`. -/
example (η : AdjunctionUnitTransformation (sheafGeometricMorphism squareProjection).inverseImage
    (sheafGeometricMorphism squareProjection).pushforward) (hη : η.IsUnit) :
    IsEquivalenceCylinder
      (shapeComparison (sheafGeometricMorphism squareProjection)
        (sheafGlobalSectionsGeometricMorphism (ULift.{1} I)) η).h ∧
    IsIso (homMk (shapeComparisonEdge (sheafGeometricMorphism squareProjection)
        (sheafGlobalSectionsGeometricMorphism (ULift.{1} I)) η)).op :=
  ⟨isEquivalenceCylinder_shapeComparison_of_isFullyFaithful_inverseImage _ _
      isFullyFaithful_sheafPullback_squareProjection η hη,
    isIso_homMk_shapeComparisonEdge_op_of_isFullyFaithful_inverseImage _ _
      isFullyFaithful_sheafPullback_squareProjection η hη⟩

/-- The shapes of `Shv(I × I)` and `Shv(I)` are homotopic. -/
example : AreHomotopic (shape (sheafGlobalSectionsGeometricMorphism (ULift.{1} (I × I))))
    (shape (sheafGlobalSectionsGeometricMorphism (ULift.{1} I))) :=
  areHomotopic_shape_sheafGlobalSections_of_isFullyFaithful squareProjection
    isFullyFaithful_sheafPullback_squareProjection

/-- Triviality of shape transfers from `I` to `I × I`. -/
example : HasTrivialShape (sheafGlobalSectionsGeometricMorphism (ULift.{1} (I × I))) :=
  (hasTrivialShape_sheafGlobalSections_iff_of_isFullyFaithful squareProjection
    isFullyFaithful_sheafPullback_squareProjection).2
    ((hasTrivialShape_sheafGlobalSectionsGeometricMorphism_iff (ULift.{1} I)).2
      hasTrivialSheafShape_unitInterval)

/-! ### Positive witness 2: identity geometric morphism on `𝒮` -/

example : HasTrivialShape idSpacesGeometricMorphism.{0} :=
  hasTrivialShape_idSpacesGeometricMorphism

example : IsShapeEquivalence idSpacesGeometricMorphism.{0} idSpacesGeometricMorphism.{0} :=
  (isShapeEquivalence_idSpaces_iff_hasTrivialShape idSpacesGeometricMorphism.{0}).2
    hasTrivialShape_idSpacesGeometricMorphism

/-! ### Negative witness 1: `S⁰ / Bool ⟶ ∗` as a geometric morphism `∏_{Bool} 𝒮 ⟶ 𝒮` -/

/-- The ∞-topos `∏_{Bool} 𝒮 ≃ Shv(S⁰)`. -/
abbrev boolTopos : SSet.{1} := ∏ᶜ (fun _ : ULift.{1} Bool ↦ spaces.{0})

theorem isInfinityTopos_boolTopos : IsInfinityTopos.{0, 1} boolTopos :=
  isInfinityTopos_pi (fun _ : ULift.{1} Bool ↦ isInfinityTopos_spaces.{0})

/-- The diagonal functor `𝒮 ⟶ ∏_{Bool} 𝒮` (inverse image of `S⁰ ⟶ ∗`). -/
def boolDiagonal : spaces.{0} ⟶ boolTopos :=
  Pi.lift (fun _ : ULift.{1} Bool ↦ 𝟙 spaces.{0})

private theorem boolDiagonal_leftExact_and_preservesColimits :
    IsLeftExact boolDiagonal ∧ PreservesSmallColimits.{0} boolDiagonal := by
  have h := (isLeftExact_and_preservesColimits_pi_iff
    isInfinityTopos_spaces.{0} (fun _ : ULift.{1} Bool ↦ isInfinityTopos_spaces.{0})
    boolDiagonal).2 (fun b ↦ by
      have hπ : boolDiagonal ≫ Pi.π (fun _ : ULift.{1} Bool ↦ spaces.{0}) b = 𝟙 spaces.{0} :=
        Pi.lift_comp_π _ b
      rw [hπ]
      refine ⟨idSpacesGeometricMorphism.{0}.leftExact, fun K _ c hc ↦ ?_⟩
      rwa [Category.comp_id])
  exact ⟨h.1, fun {K} _ c hc ↦ h.2 K c hc⟩

/-- The geometric morphism `∏_{Bool} 𝒮 ⟶ 𝒮` modeling `S⁰ / Bool ⟶ ∗`. -/
def boolToPoint : GeometricMorphism.{0, 1} boolTopos spaces.{0} :=
  let h := IsInfinityTopos.exists_rightAdjoint isInfinityTopos_spaces.{0}
    isInfinityTopos_boolTopos boolDiagonal_leftExact_and_preservesColimits.2
  { sourceTopos := isInfinityTopos_boolTopos
    targetTopos := isInfinityTopos_spaces.{0}
    pushforward := h.choose
    inverseImage := boolDiagonal
    adjunction := h.choose_spec
    leftExact := boolDiagonal_leftExact_and_preservesColimits.1 }

private theorem not_isFullyFaithful_boolDiagonal :
    ¬ SimplicialMap.IsFullyFaithful boolDiagonal := by
  intro hff
  have : boolTopos.Quasicategory := isInfinityTopos_boolTopos.quasicategory_carrier
  obtain ⟨ff⟩ := hff.ordinary
  let A : spaces.{0} _⦋0⦌ := spaces.ofKan (discreteKan PUnit.{1})
  let B : spaces.{0} _⦋0⦌ := spaces.ofKan (discreteKan Bool)
  let fFalse : discreteKan PUnit.{1} ⟶ discreteKan Bool :=
    discreteKanFunctor.map (TypeCat.ofHom fun _ : PUnit.{1} ↦ false)
  let fTrue : discreteKan PUnit.{1} ⟶ discreteKan Bool :=
    discreteKanFunctor.map (TypeCat.ofHom fun _ : PUnit.{1} ↦ true)
  let eFalse : spaces.{0}.Edge A B := spacesEdgeOfHom fFalse
  let eTrue : spaces.{0}.Edge A B := spacesEdgeOfHom fTrue
  let m : (Δ[1] : SSet.{1}) ⟶ boolTopos :=
    Pi.lift (fun b : ULift.{1} Bool ↦
      if b.down then SSet.yonedaEquiv.symm eTrue.edge else SSet.yonedaEquiv.symm eFalse.edge)
  have hm_proj (b : ULift.{1} Bool) :
      m ≫ Pi.π (fun _ : ULift.{1} Bool ↦ spaces.{0}) b =
        if b.down then SSet.yonedaEquiv.symm eTrue.edge else SSet.yonedaEquiv.symm eFalse.edge :=
    Pi.lift_comp_π _ b
  let eRaw : boolTopos _⦋1⦌ := SSet.yonedaEquiv m
  have hsrc : boolTopos.δ 1 eRaw = boolDiagonal.app (op ⦋0⦌) A := by
    apply SSet.yonedaEquiv.symm.injective
    apply Pi.hom_ext
    intro b
    have h₁ : SSet.yonedaEquiv.symm (boolTopos.δ 1 eRaw) = stdSimplex.δ (1 : Fin 2) ≫ m := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply]
    have h₂ : SSet.yonedaEquiv.symm (boolDiagonal.app (op ⦋0⦌) A) =
        SSet.yonedaEquiv.symm A ≫ boolDiagonal :=
      (SSet.yonedaEquiv_symm_comp A boolDiagonal).symm
    rw [h₁, h₂, Category.assoc, Category.assoc, hm_proj b, boolDiagonal, Pi.lift_comp_π,
      Category.comp_id]
    cases b with | up b =>
    cases b
    · change stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm eFalse.edge = _
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, eFalse.src_eq]
    · change stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm eTrue.edge = _
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, eTrue.src_eq]
  have htgt : boolTopos.δ 0 eRaw = boolDiagonal.app (op ⦋0⦌) B := by
    apply SSet.yonedaEquiv.symm.injective
    apply Pi.hom_ext
    intro b
    have h₁ : SSet.yonedaEquiv.symm (boolTopos.δ 0 eRaw) = stdSimplex.δ (0 : Fin 2) ≫ m := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply]
    have h₂ : SSet.yonedaEquiv.symm (boolDiagonal.app (op ⦋0⦌) B) =
        SSet.yonedaEquiv.symm B ≫ boolDiagonal :=
      (SSet.yonedaEquiv_symm_comp B boolDiagonal).symm
    rw [h₁, h₂, Category.assoc, Category.assoc, hm_proj b, boolDiagonal, Pi.lift_comp_π,
      Category.comp_id]
    cases b with | up b =>
    cases b
    · change stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm eFalse.edge = _
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, eFalse.tgt_eq]
    · change stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm eTrue.edge = _
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, eTrue.tgt_eq]
  let e : boolTopos.Edge (boolDiagonal.app (op ⦋0⦌) A) (boolDiagonal.app (op ⦋0⦌) B) :=
    Edge.mk eRaw hsrc htgt
  obtain ⟨g, hg⟩ := ff.map_surjective (X := HomotopyCategory.mk A) (Y := HomotopyCategory.mk B)
    (homMk e)
  have hcomp_eq (b : ULift.{1} Bool) :
      mapHomotopyCategory boolDiagonal ⋙
        mapHomotopyCategory (Pi.π (fun _ : ULift.{1} Bool ↦ spaces.{0}) b) = 𝟭 _ := by
    have hπ : boolDiagonal ≫ Pi.π (fun _ : ULift.{1} Bool ↦ spaces.{0}) b = 𝟙 spaces.{0} :=
      Pi.lift_comp_π _ b
    exact (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp boolDiagonal
      (Pi.π (fun _ : ULift.{1} Bool ↦ spaces.{0}) b))).symm.trans
      ((congrArg mapHomotopyCategory hπ).trans
        (congrArg Cat.Hom.toFunctor (hoFunctor.map_id spaces.{0})))
  have h_functor_eq {C : Type _} [Category C] {F : C ⥤ C} (hF : F = 𝟭 C) {X Y : C} (k : X ⟶ Y) :
      eqToHom (congrArg (fun G : C ⥤ C ↦ G.obj X) hF.symm) ≫ F.map k ≫
        eqToHom (congrArg (fun G : C ⥤ C ↦ G.obj Y) hF) = k := by
    subst hF
    simp
  have h_edge_eq {D : SSet.{1}} {x' y' x₀ y₀ : D _⦋0⦌} (e' : Edge x' y') (e₀ : Edge x₀ y₀)
      (hx : x' = x₀) (hy : y' = y₀) (he : e'.edge = e₀.edge) :
      eqToHom (congrArg HomotopyCategory.mk hx.symm) ≫ homMk e' ≫
        eqToHom (congrArg HomotopyCategory.mk hy) = homMk e₀ := by
    subst hx hy
    rw [Edge.ext he]
    simp
  have hobj_eq (b : ULift.{1} Bool) (X : spaces.{0} _⦋0⦌) :
      (Pi.π (fun _ : ULift.{1} Bool ↦ spaces.{0}) b).app (op ⦋0⦌) (boolDiagonal.app (op ⦋0⦌) X) =
        X := by
    have hπ : boolDiagonal ≫ Pi.π (fun _ : ULift.{1} Bool ↦ spaces.{0}) b = 𝟙 spaces.{0} :=
      Pi.lift_comp_π _ b
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hπ (op ⦋0⦌)) X
  have hmap_false : (e.map (Pi.π (fun _ : ULift.{1} Bool ↦ spaces.{0}) ⟨false⟩)).edge =
      eFalse.edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv m) ≫ _ = _
    rw [Equiv.symm_apply_apply, hm_proj ⟨false⟩]
    rfl
  have hmap_true : (e.map (Pi.π (fun _ : ULift.{1} Bool ↦ spaces.{0}) ⟨true⟩)).edge =
      eTrue.edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv m) ≫ _ = _
    rw [Equiv.symm_apply_apply, hm_proj ⟨true⟩]
    rfl
  have hg_false : homMk eFalse = g := by
    have h₁ := h_functor_eq (hcomp_eq ⟨false⟩) g
    have h₂ := h_edge_eq (e.map (Pi.π (fun _ : ULift.{1} Bool ↦ spaces.{0}) ⟨false⟩)) eFalse
      (hobj_eq ⟨false⟩ A) (hobj_eq ⟨false⟩ B) hmap_false
    have hmap : (mapHomotopyCategory boolDiagonal ⋙
        mapHomotopyCategory (Pi.π (fun _ : ULift.{1} Bool ↦ spaces.{0}) ⟨false⟩)).map g =
        homMk (e.map (Pi.π (fun _ : ULift.{1} Bool ↦ spaces.{0}) ⟨false⟩)) := by
      change (mapHomotopyCategory (Pi.π (fun _ : ULift.{1} Bool ↦ spaces.{0}) ⟨false⟩)).map
        ((mapHomotopyCategory boolDiagonal).map g) = _
      rw [hg]
      rfl
    rw [hmap] at h₁
    exact h₂.symm.trans h₁
  have hg_true : homMk eTrue = g := by
    have h₁ := h_functor_eq (hcomp_eq ⟨true⟩) g
    have h₂ := h_edge_eq (e.map (Pi.π (fun _ : ULift.{1} Bool ↦ spaces.{0}) ⟨true⟩)) eTrue
      (hobj_eq ⟨true⟩ A) (hobj_eq ⟨true⟩ B) hmap_true
    have hmap : (mapHomotopyCategory boolDiagonal ⋙
        mapHomotopyCategory (Pi.π (fun _ : ULift.{1} Bool ↦ spaces.{0}) ⟨true⟩)).map g =
        homMk (e.map (Pi.π (fun _ : ULift.{1} Bool ↦ spaces.{0}) ⟨true⟩)) := by
      change (mapHomotopyCategory (Pi.π (fun _ : ULift.{1} Bool ↦ spaces.{0}) ⟨true⟩)).map
        ((mapHomotopyCategory boolDiagonal).map g) = _
      rw [hg]
      rfl
    rw [hmap] at h₁
    exact h₂.symm.trans h₁
  have heq : homMk eFalse = homMk eTrue := hg_false.trans hg_true.symm
  have hπ₀ := mapπ₀_spacesHom_eq_of_homMk_eq heq
  have hval := congrFun hπ₀ (π₀.mk (X := (discreteKan PUnit.{1}).obj) PUnit.unit)
  dsimp only [eFalse, eTrue] at hval
  rw [spacesHom_spacesEdgeOfHom fFalse, spacesHom_spacesEdgeOfHom fTrue] at hval
  have hbool := congrArg (π₀DiscreteKanEquiv Bool) hval
  exact Bool.false_ne_true hbool

/-- For `boolToPoint : ∏_{Bool} 𝒮 ⟶ 𝒮`, the inverse image is not fully faithful, every unit
transformation fails to be an equivalence, `boolToPoint` is not a shape equivalence, and the
shape of `∏_{Bool} 𝒮` is not homotopic to the shape of `𝒮`. -/
example :
    ¬ SimplicialMap.IsFullyFaithful boolToPoint.inverseImage ∧
    ¬ HasTrivialShape boolToPoint ∧
    ¬ AreHomotopic (shape boolToPoint) (shape idSpacesGeometricMorphism.{0}) ∧
    ¬ IsShapeEquivalence boolToPoint idSpacesGeometricMorphism.{0} := by
  have hnotff : ¬ SimplicialMap.IsFullyFaithful boolToPoint.inverseImage :=
    not_isFullyFaithful_boolDiagonal
  have hnottriv : ¬ HasTrivialShape boolToPoint :=
    fun h ↦ hnotff ((hasTrivialShape_iff_isFullyFaithful_inverseImage boolToPoint).1 h)
  refine ⟨hnotff, hnottriv, ?_, ?_⟩
  · rw [shape_idSpacesGeometricMorphism]
    exact hnottriv
  · exact fun h ↦ hnottriv ((isShapeEquivalence_idSpaces_iff_hasTrivialShape boolToPoint).1 h)

/-- Every unit transformation `η` of `boolToPoint` fails to be an equivalence cylinder, and its
induced shape comparison fails to be an equivalence cylinder. -/
example (η : AdjunctionUnitTransformation boolToPoint.inverseImage boolToPoint.pushforward)
    (hη : η.IsUnit) :
    ¬ IsEquivalenceCylinder η.h ∧
    ¬ IsEquivalenceCylinder (shapeComparison boolToPoint idSpacesGeometricMorphism.{0} η).h := by
  have hnotff : ¬ SimplicialMap.IsFullyFaithful boolToPoint.inverseImage :=
    not_isFullyFaithful_boolDiagonal
  refine ⟨fun h ↦ hnotff
      ((isEquivalenceCylinder_unit_iff_isFullyFaithful_inverseImage boolToPoint η hη).1 h),
    fun h ↦ hnotff ((hasTrivialShape_iff_isFullyFaithful_inverseImage boolToPoint).1
      ((isShapeEquivalence_idSpaces_iff_hasTrivialShape boolToPoint).1 ⟨η, hη, h⟩))⟩

/-! ### Negative witness 2: `∅ ⟶ ∗` for topological sheaf ∞-topoi -/

/-- The unique continuous map from the empty space to the one-point space. -/
def emptyToPoint : C(ULift.{1} PEmpty.{1}, ULift.{1} PUnit.{1}) :=
  ⟨fun _ ↦ ⟨PUnit.unit⟩, continuous_const⟩

/-- The one-point space has trivial shape, while the empty space does not; hence `emptyToPoint`
fails to be a shape equivalence and its inverse image fails to be fully faithful. -/
example :
    HasTrivialShape (sheafGlobalSectionsGeometricMorphism (ULift.{1} PUnit.{1})) ∧
    ¬ HasTrivialShape (sheafGlobalSectionsGeometricMorphism (ULift.{1} PEmpty.{1})) ∧
    ¬ AreHomotopic
        (shape (sheafGlobalSectionsGeometricMorphism (ULift.{1} PEmpty.{1})))
        (shape (sheafGlobalSectionsGeometricMorphism (ULift.{1} PUnit.{1}))) ∧
    ¬ IsShapeEquivalence (sheafGeometricMorphism emptyToPoint)
        (sheafGlobalSectionsGeometricMorphism (ULift.{1} PUnit.{1})) ∧
    ¬ SimplicialMap.IsFullyFaithful (sheafGeometricMorphism emptyToPoint).inverseImage := by
  have hpunit : HasTrivialShape (sheafGlobalSectionsGeometricMorphism (ULift.{1} PUnit.{1})) := by
    rw [← isShapeEquivalence_idSpaces_iff_hasTrivialShape]
    exact isShapeEquivalence_of_categoricalEquivalence
      (sheafGlobalSectionsGeometricMorphism (ULift.{1} PUnit.{1}))
      idSpacesGeometricMorphism.{0} isCategoricalEquivalence_sheafGlobalSections
  have hpempty : ¬ HasTrivialShape (sheafGlobalSectionsGeometricMorphism (ULift.{1} PEmpty.{1})) :=
    fun h ↦ by
      obtain ⟨⟨x⟩⟩ :=
        ((hasTrivialShape_sheafGlobalSectionsGeometricMorphism_iff (ULift.{1} PEmpty.{1})).1
          h).nonempty
      exact x.elim
  refine ⟨hpunit, hpempty, fun h ↦ hpempty (h.trans hpunit), fun h ↦ hpempty
      ((h.hasTrivialShape_iff (sheafGlobalSectionsGeometricMorphism (ULift.{1} PEmpty.{1}))
        ((sheafGeometricMorphism_comp_globalSections_pushforward emptyToPoint).symm ▸ .refl _)).2
        hpunit),
    fun h ↦ hpempty
      ((hasTrivialShape_sheafGlobalSections_iff_of_isFullyFaithful emptyToPoint h).2 hpunit)⟩

end

end Examples.CellLikeShapeEquivalence
