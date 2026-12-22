module

import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter1.QuillenAdjunctionLocalization
import HigherToposTheory.Chapter1.SimplicialSetSelfTensor

/-!
# Recovering a localization from its identity Quillen adjunction

Let `L` be the localization of the Kan–Quillen model structure at the map from the two endpoints
of an edge to the edge. The identity is a simplicial Quillen adjunction from the Kan–Quillen model
structure to `L`. Its right derived functor is fully faithful, but its left derived functor is not
an equivalence, since it inverts the localizing map. The model structure which HTT A.3.7.10 attaches
to this adjunction turns it into a Quillen equivalence. The localizing map is one of its weak
equivalences, so it differs from the Kan–Quillen model structure.
-/

open CategoryTheory HigherToposTheory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

namespace QuillenAdjunctionLocalizationExamples

attribute [local instance] kanQuillenModelCategory

local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf _

local instance (priority := 2000) : EnrichedCategory SSet.{0} SSet.{0} :=
  EnrichedOrdinaryCategory.toEnrichedCategory

private abbrev endpoints : (∂Δ[1] : SSet.{0}) ⟶ Δ[1] := (boundary 1).ι

/-! ### The endpoint inclusion is not a weak equivalence -/

private abbrev twoPoints : SSet.{0} := (Functor.const _).obj Bool

private theorem boundary_constant {n : SimplexCategory} (x : (∂Δ[1] : SSet.{0}).obj (op n))
    (i j : Fin (n.len + 1)) : stdSimplex.asOrderHom x.1 i = stdSimplex.asOrderHom x.1 j := by
  by_contra h
  refine x.2 fun k ↦ ?_
  by_cases hk : stdSimplex.asOrderHom x.1 i = k
  · exact ⟨i, hk⟩
  · exact ⟨j, by omega⟩

/-- The map which names the two points. -/
private def namePoints : (∂Δ[1] : SSet.{0}) ⟶ twoPoints where
  app n := ↾fun x ↦ decide (stdSimplex.asOrderHom x.1 0 = 0)
  naturality m n φ := by
    ext x
    exact congrArg (fun k ↦ decide (k = 0)) (boundary_constant x (φ.unop.toOrderHom 0) 0)

private theorem namePoints_not_extend (g : (Δ[1] : SSet.{0}) ⟶ twoPoints) :
    endpoints ≫ g ≠ namePoints := by
  intro h
  have hv (k : Fin 2) : SSet.yonedaEquiv g = decide (k = 0) := by
    let x : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm k
    have hk : x ∈ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj (op ⦋0⦌) := by
      intro hs
      obtain ⟨a, ha⟩ := hs (k + 1)
      have hk : k = k + 1 := ha
      omega
    have h₁ : g.app (op ⦋0⦌) x = decide (k = 0) :=
      congrArg (fun f : (∂Δ[1] : SSet.{0}) ⟶ twoPoints ↦ f.app (op ⦋0⦌) ⟨x, hk⟩) h
    have h₂ : g.app (op ⦋0⦌) x = SSet.yonedaEquiv g := by
      obtain ⟨y, rfl⟩ := SSet.yonedaEquiv.symm.surjective g
      rw [Equiv.apply_symm_apply]
      rfl
    exact h₂.symm.trans h₁
  have h₀ := (hv 0).symm.trans (hv 1)
  simp at h₀

private theorem endpoints_not_weakEquivalence : ¬ WeakEquivalence endpoints := by
  intro hw
  have : Mono endpoints := inferInstanceAs (Mono (boundary 1).ι)
  have hc : Cofibration endpoints := (SSet.modelCategoryQuillen.cofibration_iff _).2 this
  have : IsFibrant twoPoints := (isFibrant_iff _).2
    (show twoPoints.KanComplex from inferInstance)
  let sq : CommSq namePoints endpoints (terminal.from twoPoints) (terminal.from _) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  exact namePoints_not_extend sq.lift sq.fac_left

/-! ### The identity as a simplicial adjunction -/

private def idIso : 𝟭 SSet.{0} ≅ enrichedUnderlying (EnrichedFunctor.id SSet.{0} SSet.{0}) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro X Y f
    change f ≫ 𝟙 Y = 𝟙 X ≫ (eHomEquiv SSet.{0}).symm (eHomEquiv SSet.{0} f ≫ 𝟙 _)
    rw [Category.comp_id, Category.comp_id, Category.id_comp, Equiv.symm_apply_apply])

private def idAdj : 𝟭 SSet.{0} ⊣ enrichedUnderlying (EnrichedFunctor.id SSet.{0} SSet.{0}) :=
  Adjunction.id.ofNatIsoRight idIso

private theorem idAdj_homEquiv_symm {X Y : SSet.{0}} (f : X ⟶ Y) :
    (idAdj.homEquiv X Y).symm f = f := by
  apply (Equiv.symm_apply_eq _).2
  rw [Adjunction.homEquiv_unit]
  exact (Category.comp_id f).symm.trans (idIso.hom.naturality f)

private theorem idAdj_isIso (X Z : SSet.{0}) : IsIso (enrichedAdjunctionHom idAdj X Z) := by
  have h : enrichedAdjunctionHom idAdj X Z = 𝟙 (EnrichedCategory.Hom X Z : SSet.{0}) := by
    change 𝟙 (EnrichedCategory.Hom X Z : SSet.{0}) ≫ eHomWhiskerRight SSet.{0} (𝟙 X) Z = 𝟙 _
    rw [eHomWhiskerRight_id, Category.comp_id]
  rw [h]
  exact inferInstanceAs (IsIso (𝟙 (EnrichedCategory.Hom X Z : SSet.{0})))

/-! ### The localization -/

private theorem isCofibrant (X : SSet.{0}) : IsCofibrant X :=
  (isCofibrant_iff X).2 ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance)

private theorem inverts_and_not_isEquivalence {C D : Type*} [Category* C] [Category* D]
    [ModelCategory C] [ModelCategory D] {F : C ⥤ D} {G : D ⥤ C} {adj : F ⊣ G}
    (h : IsQuillenAdjunction adj) {X Y : C} (hX : IsCofibrant X) (hY : IsCofibrant Y) (f : X ⟶ Y)
    (hf : ¬ WeakEquivalence f) (hF : weakEquivalences D (F.map f)) :
    h.leftDerivedInverted f ∧ ¬ h.leftDerived.IsEquivalence := by
  have hi := (h.leftDerivedInverted_iff_of_cofibrant f).2 ⟨hF⟩
  refine ⟨hi, fun _ ↦ hf ((weakEquivalence_iff_localization_isIso f).2 ?_)⟩
  have : IsIso (h.leftDerived.map ((weakEquivalences C).Q.map f)) := hi
  exact isIso_of_reflects_iso _ h.leftDerived

example : ∃ (L : ModelCategory SSet.{0})
    (h : @IsQuillenAdjunction _ _ _ _ kanQuillenModelCategory L _ _ idAdj)
    (M : ModelCategory SSet.{0}) (q : @IsQuillenAdjunction _ _ _ _ M L _ _ idAdj),
    ¬ modelWeakEquivalences kanQuillenModelCategory endpoints ∧
    modelWeakEquivalences M endpoints ∧
    (@IsQuillenAdjunction.rightDerived _ _ _ _ kanQuillenModelCategory L _ _ _ h).Full ∧
    (@IsQuillenAdjunction.rightDerived _ _ _ _ kanQuillenModelCategory L _ _ _ h).Faithful ∧
    ¬ (@IsQuillenAdjunction.leftDerived _ _ _ _ kanQuillenModelCategory L _ _ _ h).IsEquivalence ∧
    (@IsQuillenAdjunction.leftDerived _ _ _ _ M L _ _ _ q).IsEquivalence := by
  obtain ⟨hP, hI, hJ, hc, ht⟩ := KanModelStructure.combinatorial.{0}
  let T := simplicialSetTensorCotensor.{0}
  have hT : T.IsModelCompatible := simplicialSetTensorCotensor_isModelCompatible
  have hnot : ¬ modelWeakEquivalences kanQuillenModelCategory endpoints :=
    fun hw ↦ endpoints_not_weakEquivalence ⟨hw⟩
  let S : MorphismProperty SSet.{0} := .ofHoms fun _ : Unit ↦ endpoints
  obtain ⟨L, hcof, hweak, ⟨I', _, hI'⟩, ⟨J', _, hJ'⟩, hTL, -, -⟩ :=
    exists_bousfieldLocalization.{0} T hT KanModelStructure.leftProper _ _ hc ht S
  have hle : modelWeakEquivalences kanQuillenModelCategory ≤ modelWeakEquivalences L :=
    (@weakEquivalences_le_bousfieldWeakEquivalences _ _ _ kanQuillenModelCategory T hT S).trans
      hweak.ge
  have hend : modelWeakEquivalences L endpoints :=
    hweak.ge _ (@le_bousfieldWeakEquivalences _ _ _ kanQuillenModelCategory T hT S _ _ _ ⟨()⟩)
  let h : @IsQuillenAdjunction _ _ _ _ kanQuillenModelCategory L _ _ idAdj :=
    @IsQuillenAdjunction.mk _ _ _ _ kanQuillenModelCategory L _ _ _
      (fun _ _ f hf ↦ hcof.ge _ hf) (fun _ _ f hf ↦ ⟨hcof.ge _ hf.1, hle _ hf.2⟩)
  have hR := @IsQuillenAdjunction.rightDerived_full_and_faithful _ _ _ _
    kanQuillenModelCategory L _ _ _ h (fun X Y _ _ f hf ↦ by
      have hf' := @WeakEquivalence.mk _ _ _ _ f L.categoryWithWeakEquivalences (hle _
        (@WeakEquivalence.mem _ _ _ _ f kanQuillenModelCategory.categoryWithWeakEquivalences hf))
      exact (idAdj_homEquiv_symm (X := X) (Y := Y) f).symm ▸ hf')
  have hinv := @inverts_and_not_isEquivalence _ _ _ _ kanQuillenModelCategory L _ _ _ h _ _
    (isCofibrant _) (isCofibrant _) endpoints endpoints_not_weakEquivalence hend
  obtain ⟨M, -, hMw, -, -, -, -, -, q, hq⟩ :=
    @exists_quillenAdjunctionLocalization.{0} _ _ _ _ kanQuillenModelCategory L _ _ _ _ _ _ _
      T T hT hTL KanModelStructure.leftProper _ _ hc I' J' _ _ hI' hJ' h idAdj_isIso
  exact ⟨L, h, M, q, hnot, (hMw _).2 hinv.1, hR.1, hR.2, hinv.2, hq hR⟩

end QuillenAdjunctionLocalizationExamples

end
