module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.ModelPresentation
public import HigherToposTheory.Chapter4.DerivedConeMappingTests
public import HigherToposTheory.Chapter1.SimplicialTensorMate
import HigherToposTheory.Chapter1.EnrichedQuillenEquivalence
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type
import all HigherToposTheory.Chapter1.SimplicialTensorMate

/-!
# Mapping-space tests for the limit cone of HTT Proposition A.3.6.15

[HTT Proposition A.3.6.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=920),
printed pp. 902–903. The proof tests the original cone of `Z` with the
simplicial mapping spaces out of every fibrant-cofibrant object, as in HTT
Proposition A.3.3.12. This file gives the reflection direction for the literal
cone at the greatest element and the invariance of such cones under objectwise
weak equivalences of the whole diagram.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Opposite SSet
open EnrichedOrdinaryCategory MonoidalCategory
open scoped Simplicial SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### The cone at the greatest element -/

section TopCone

variable {A : Type u} [PartialOrder A] [OrderTop A] {D : Type*} [Category* D]

@[simp]
theorem topCone_π_app (F : Aᵒᵖ ⥤ D) (a : (BelowTop A)ᵒᵖ) :
    (topCone F).π.app a = F.map ((homOfLE (le_top : a.unop.val ≤ ⊤)).op) := rfl

/-- Mapping a cone at the greatest element gives the cone of the composite. -/
theorem topCone_mapCone {E : Type*} [Category* E] (F : Aᵒᵖ ⥤ D) (G : D ⥤ E) :
    G.mapCone (topCone F) = topCone (F ⋙ G) := rfl

end TopCone

/-! ### Invariance under objectwise weak equivalences -/

section Invariance

variable {J : Type u} [SmallCategory J] {M : Type v} [Category.{u} M] [ModelCategory M]
  [IsLocallyPresentable.{u} M] {I G : MorphismProperty M} [IsSmall.{u} I] [IsSmall.{u} G]
  (hI : I.rlp = trivialFibrations M) (hG : G.rlp = fibrations M)

include hI hG in
/-- Two cones related by an objectwise weak equivalence of diagrams and a weak
equivalence of apexes, compatible with all legs, are homotopy limits together. -/
theorem isHomotopyLimit_iff_of_weakEquivalence [HasLimitsOfShape J M] {F F' : J ⥤ M}
    (c : Cone F) (c' : Cone F') (φ : F ⟶ F') (e : c.pt ⟶ c'.pt)
    (hφ : ∀ j, WeakEquivalence (φ.app j)) [WeakEquivalence e]
    (w : ∀ j, c.π.app j ≫ φ.app j = e ≫ c'.π.app j) :
    IsHomotopyLimit c ↔ IsHomotopyLimit c' := by
  obtain ⟨R'⟩ := exists_injectiveFibrantReplacement hI hG F'
  let R : InjectiveFibrantReplacement F :=
    ⟨R'.diagram, φ ≫ R'.hom, (diagramWeakEquivalences_iff _).2 (fun j ↦ by
      let := (diagramWeakEquivalences_iff _).1 R'.weakEquivalence j
      change WeakEquivalence (φ.app j ≫ R'.hom.app j)
      infer_instance), R'.fibrant⟩
  have hc : R.comparison c = e ≫ R'.comparison c' := by
    apply limit.hom_ext
    intro j
    simp only [InjectiveFibrantReplacement.comparison, limit.lift_π, Cone.postcompose_obj_π,
      NatTrans.comp_app, Category.assoc, R]
    rw [← Category.assoc, w, Category.assoc]
  rw [isHomotopyLimit_iff_of_injectiveReplacement hI hG c R,
    isHomotopyLimit_iff_of_injectiveReplacement hI hG c' R', hc, weakEquivalence_precomp_iff]

include hI hG in
/-- Cones at the greatest element are invariant under an objectwise weak
equivalence of contravariant diagrams. -/
theorem isHomotopyLimit_topCone_iff {A : Type u} [PartialOrder A] [OrderTop A]
    [HasLimitsOfShape (BelowTop A)ᵒᵖ M] {F F' : Aᵒᵖ ⥤ M} (φ : F ⟶ F')
    (hφ : ∀ a, WeakEquivalence (φ.app a)) :
    IsHomotopyLimit (topCone F) ↔ IsHomotopyLimit (topCone F') := by
  let := hφ (op ⊤)
  exact isHomotopyLimit_iff_of_weakEquivalence hI hG (topCone F) (topCone F')
    (Functor.whiskerLeft belowTopInclusion.op φ) (φ.app (op ⊤)) (fun a ↦ hφ _)
    (fun a ↦ φ.naturality _)

end Invariance

/-! ### The Kan–Quillen model on simplicial sets -/

section KanQuillen

attribute [local instance] kanQuillenModelCategory

theorem kanQuillen_boundary_rlp :
    SSet.modelCategoryQuillen.I.{u}.rlp = trivialFibrations SSet.{u} := by
  rw [← SSet.rlp_monomorphisms, ← SSet.modelCategoryQuillen.cofibrations_eq, cofibrations_rlp]

theorem kanQuillen_horn_rlp :
    SSet.modelCategoryQuillen.J.{u}.rlp = fibrations SSet.{u} :=
  SSet.modelCategoryQuillen.fibrations_eq.symm

theorem kanQuillen_isLocallyPresentable : IsLocallyPresentable.{u} SSet.{u} := by
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  exact ⟨Cardinal.aleph0, inferInstance, inferInstance⟩

theorem kanQuillen_boundary_isSmall : IsSmall.{u} SSet.modelCategoryQuillen.I.{u} :=
  isSmall_ofHoms _

theorem kanQuillen_horn_isSmall : IsSmall.{u} SSet.modelCategoryQuillen.J.{u} :=
  inferInstance

/-- Cones of Kan–Quillen diagrams at the greatest element are invariant under an
objectwise weak equivalence. -/
theorem isHomotopyLimit_topCone_iff_kanQuillen {A : Type u} [PartialOrder A] [OrderTop A]
    {F F' : Aᵒᵖ ⥤ SSet.{u}} (φ : F ⟶ F') (hφ : ∀ a, WeakEquivalence (φ.app a)) :
    IsHomotopyLimit (topCone F) ↔ IsHomotopyLimit (topCone F') := by
  let := kanQuillen_isLocallyPresentable.{u}
  let := kanQuillen_boundary_isSmall.{u}
  let := kanQuillen_horn_isSmall.{u}
  exact isHomotopyLimit_topCone_iff kanQuillen_boundary_rlp kanQuillen_horn_rlp φ hφ

end KanQuillen

/-! ### Reflection of homotopy limits by the mapping spaces -/

section Reflection

variable {M : Type v} [Category.{u} M] [ModelCategory M] [EnrichedOrdinaryCategory SSet.{u} M]

attribute [local instance] kanQuillenModelCategory

local notation "Q[" C "]" => MorphismProperty.Q (weakEquivalences C)

/-- Weak equivalences between fibrant objects are detected by the mapping spaces
out of all fibrant-cofibrant objects. -/
theorem weakEquivalence_of_bifibrant_mappingSpaces (E : EnrichedModelTensors SSet.{u} M)
    {X Y : M} [IsFibrant X] [IsFibrant Y] (g : X ⟶ Y)
    (hg : ∀ (C : M) [IsCofibrant C] [IsFibrant C],
      WeakEquivalence (((eHomFunctor SSet.{u} M).obj (op C)).map g)) : WeakEquivalence g := by
  let : IsCofibrant (𝟙_ SSet.{u}) :=
    (SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance
  apply (weakEquivalence_iff_localization_isIso g).2
  apply isIso_of_yoneda_map_bijective
  intro W
  let L := Q[M]
  let K : BifibrantObject M ⥤ _ := BifibrantObject.ι ⋙ L
  let : K.EssSurj := Localization.essSurj K (weakEquivalences (BifibrantObject M))
  let a := K.objPreimage W
  let e : L.obj a.1 ≅ W := K.objObjPreimageIso W
  have hb : Function.Bijective (fun z : L.obj a.1 ⟶ L.obj X ↦ z ≫ L.map g) := by
    let eX := E.unitLocalizedHomEquiv a.1 X
    let eY := E.unitLocalizedHomEquiv a.1 Y
    have hw : IsIso ((Q[SSet.{u}]).map (((eHomFunctor SSet.{u} M).obj (op a.1)).map g)) :=
      (weakEquivalence_iff_localization_isIso _).1 (hg a.1)
    let eH := Iso.homCongr (Iso.refl ((Q[SSet.{u}]).obj (𝟙_ SSet.{u})))
      (asIso ((Q[SSet.{u}]).map (((eHomFunctor SSet.{u} M).obj (op a.1)).map g)))
    convert ((eX.trans eH).trans eY.symm).bijective using 1
    funext z
    obtain ⟨f, rfl⟩ := map_surjective_of_isLocalization (X := a.1) (Y := X) L z
    apply eY.injective
    change eY (L.map f ≫ L.map g) = eY (eY.symm (eH (eX (L.map f))))
    rw [Equiv.apply_symm_apply, ← L.map_comp]
    simp only [eH, Iso.homCongr, Iso.refl_inv, asIso_hom, Category.id_comp]
    change E.unitLocalizedHomEquiv a.1 Y ((Q[M]).map (f ≫ g)) =
      E.unitLocalizedHomEquiv a.1 X ((Q[M]).map f) ≫
        (Q[SSet.{u}]).map (((eHomFunctor SSet.{u} M).obj (op a.1)).map g)
    rw [E.unitLocalizedHomEquiv_map, E.unitLocalizedHomEquiv_map, ← Functor.map_comp]
    congr 1
    rw [eHomEquiv_comp]
    rfl
  let eX := Iso.homCongr e.symm (Iso.refl (L.obj X))
  let eY := Iso.homCongr e (Iso.refl (L.obj Y))
  have H := eY.bijective.comp (hb.comp eX.bijective)
  simpa only [Function.comp_def, eX, eY, Iso.homCongr_apply, Iso.symm_inv, Iso.refl_hom,
    Category.comp_id, Category.assoc, Iso.inv_hom_id_assoc] using H

variable [IsLocallyPresentable.{u} M] {I G : MorphismProperty M} [IsSmall.{u} I] [IsSmall.{u} G]
  (hI : I.rlp = trivialFibrations M) (hG : G.rlp = fibrations M)

include hI hG in
/-- **HTT Proposition A.3.3.12, reflection direction.** In a simplicial model
category, a cone with fibrant apex over an objectwise fibrant diagram is a
homotopy limit when its mapping-space cones out of every fibrant-cofibrant
object are homotopy limits of Kan–Quillen diagrams. -/
theorem isHomotopyLimit_of_mappingSpaces (T : SimplicialTensorCotensor (C := M))
    (hT : T.IsModelCompatible) {J : Type u} [SmallCategory J] [HasLimitsOfShape J M]
    {F : J ⥤ M} (c : Cone F) [IsFibrant c.pt] (hF : ∀ j, IsFibrant (F.obj j))
    (h : ∀ (C : M) [IsCofibrant C] [IsFibrant C],
      IsHomotopyLimit (((eHomFunctor SSet.{u} M).obj (op C)).mapCone c)) :
    IsHomotopyLimit c := by
  let E := T.enrichedModelTensors hT
  obtain ⟨S⟩ := exists_injectiveFibrantReplacement hI hG F
  obtain ⟨A, _, _, _, _, hC, hW, hFib, _⟩ := exists_injectiveDiagramModelCategory J M I G hI hG
  let : ModelCategory (J ⥤ M) := A
  let : IsFibrant S.diagram := by
    rw [isFibrant_iff_of_isTerminal _ (Functor.isTerminalConst J terminalIsTerminal),
      fibration_iff, hFib]
    exact S.fibrant
  have hS (j : J) : IsFibrant (S.diagram.obj j) := (isFibrant_iff _).2
    ((projectiveFibrations_iff _).1 (injectiveFibrations_le_projectiveFibrations J M _ S.fibrant) j)
  let : IsFibrant (limit S.diagram) :=
    (isQuillenAdjunction_constLim_injective hC hW).isFibrant_obj _
  refine ⟨S, ?_⟩
  apply weakEquivalence_of_bifibrant_mappingSpaces E
  intro C _ _
  let q : IsQuillenAdjunction (T.tensorHom.adj C) := E.tensorHomQuillen C
  let Gc := (eHomFunctor SSet.{u} M).obj (op C)
  let := (T.tensorHom.adj C).isRightAdjoint
  let V : InjectiveFibrantReplacement (F ⋙ Gc) :=
    ⟨S.diagram ⋙ Gc, Functor.whiskerRight S.hom Gc,
      (diagramWeakEquivalences_iff _).2 (fun j ↦ by
        let := hF j
        let := hS j
        let := (diagramWeakEquivalences_iff _).1 S.weakEquivalence j
        exact q.map_fibrant_weakEquivalence (S.hom.app j)),
      q.isInjectivelyFibrant_comp S.fibrant⟩
  let := kanQuillen_isLocallyPresentable.{u}
  let := kanQuillen_boundary_isSmall.{u}
  let := kanQuillen_horn_isSmall.{u}
  have hv := (isHomotopyLimit_iff_of_injectiveReplacement kanQuillen_boundary_rlp
    kanQuillen_horn_rlp _ V).1 (h C)
  let e := preservesLimitIso Gc S.diagram
  have hmap : Gc.map (S.comparison c) ≫ e.hom = V.comparison (Gc.mapCone c) := by
    apply limit.hom_ext
    intro j
    rw [Category.assoc, preservesLimitIso_hom_π, ← Gc.map_comp]
    dsimp only [InjectiveFibrantReplacement.comparison]
    rw [limit.lift_π, limit.lift_π]
    exact Gc.map_comp _ _
  exact weakEquivalence_of_postcomp_of_fac hmap

end Reflection

end

end HigherToposTheory.WeakExponentialLimit
