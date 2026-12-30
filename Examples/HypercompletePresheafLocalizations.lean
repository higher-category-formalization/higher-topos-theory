module

import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter6.HypercompletePresheafLocalizations
import HigherToposTheory.Chapter7.ContinuousMapGeometricMorphism
import HigherToposTheory.Chapter7.NonHypercompleteNoetherianSpace
import HigherToposTheory.Chapter7.PresheavesHypercomplete
import Mathlib.CategoryTheory.Sites.Sheafification

/-!
# Moving Examples for HTT Remark 6.1.0.5

1. **Set-valued presheaves on the walking arrow `Fin 2`**:
   We equip `Fin 2` with the nontrivial Grothendieck topology `openAtOneTopology` in which every
   sieve covers `0` (so `0` is empty-covered) while only the maximal sieve covers `1`.
   - The sheaf `nonconstantSheafPresheaf` sends `0 ↦ PUnit` and `1 ↦ Bool` (so its values at `0`
     and `1` are not equivalent), while the constant presheaf `Bool` is not a sheaf.
   - `isAccessible_rightAdjoint_of_isLeftExactPresheafLocalization`,
     `isAccessible_localizationEndofunctor_of_isLeftExactPresheafLocalization`, and
     `isLocallyPresentable_of_isLeftExactPresheafLocalization` show automatic accessibility of the
     right adjoint `sheafToPresheaf`, the localization endofunctor
     `presheafToSheaf ⋙ sheafToPresheaf`, and the sheaf category.
2. **Hypercomplete `S`-valued presheaf localizations**:
   - Let `PseudoShv := sheavesOfSpace (ULift.{1} (ULift.{0} PseudoSphere)) spaces.{0}` be the
     ∞-topos of sheaves of spaces on the infinite pseudosphere. Since `PseudoShv` is not
     hypercomplete (`hypercompletion_sheavesOfSpace_pseudoSphere_ne_top`), its hypercompletion
     `hypercompletion PseudoShv` is a strictly smaller, nontrivial hypercomplete left exact
     localization of `PseudoShv` (and hence of `PresheafAmbient.presheaves C` for its presenting
     small site `C`).
   - Applying `isAccessibleLeftExactLocalization_of_hypercompletion_eq_top` and
     `exists_isKappaContinuousOfSize_and_isInfinityTopos_of_hypercomplete_presheaves` (using only
     left exactness and hypercompleteness, forgetting accessibility) recovers automatic
     accessibility (`IsKappaContinuousOfSize`) and `IsInfinityTopos`.
   - Also instantiates
     `exists_isKappaContinuousOfSize_and_isInfinityTopos_of_hypercomplete_printedPresheaves` on the
     moving presheaf ∞-category `presheaves Δ[1]`.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial

namespace HigherToposTheory.Examples.HypercompletePresheafLocalizations

noncomputable section

/-! ### 1. Moving set-valued localization on the walking arrow `Fin 2` -/

/-- Nontrivial Grothendieck topology on `Fin 2` where every sieve covers `0` and only `⊤` covers
`1`. -/
def openAtOneTopology : GrothendieckTopology (Fin 2) where
  sieves X := if X = 0 then Set.univ else {⊤}
  top_mem' X := by
    by_cases h : X = 0 <;> simp [h]
  pullback_stable' {X Y} S f hS := by
    by_cases hY : Y = 0
    · simp [hY]
    · have hY1 : Y = 1 := by omega
      have hX1 : X = 1 := by
        have hle : Y ≤ X := leOfHom f
        omega
      simp only [hY, hX1, ↓reduceIte, Set.mem_singleton_iff] at hS ⊢
      subst hS
      exact Sieve.pullback_top
  transitive' {X} S hS R hR := by
    by_cases hX : X = 0
    · simp [hX]
    · simp only [hX, ↓reduceIte, Set.mem_singleton_iff] at hS ⊢
      subst hS
      have h1 := hR (Y := X) (f := 𝟙 X) trivial
      simp only [hX, ↓reduceIte, Set.mem_singleton_iff] at h1
      simpa using h1

/-- Nonconstant presheaf on `Fin 2` sending `0 ↦ PUnit` and `1 ↦ Bool`. -/
def nonconstantSheafPresheaf : (Fin 2)ᵒᵖ ⥤ Type 0 where
  obj X := if X.unop = 0 then PUnit else Bool
  map {X Y} f :=
    TypeCat.ofHom fun x ↦
      if hY : Y.unop = 0 then
        by simpa [hY] using PUnit.unit
      else
        have hX : X.unop ≠ 0 := by
          have hle : Y.unop ≤ X.unop := leOfHom f.unop
          omega
        by simpa [hY] using (by simpa [hX] using x : Bool)
  map_id X := by
    ext x
    by_cases hX : X.unop = 0
    · have : Subsingleton (if X.unop = 0 then PUnit else Bool) := by simp [hX]; infer_instance
      exact Subsingleton.elim _ _
    · simp [hX]
  map_comp {X Y Z} f g := by
    ext x
    by_cases hZ : Z.unop = 0
    · simp [hZ]
    · have hY : Y.unop ≠ 0 := by
        have hle : Z.unop ≤ Y.unop := leOfHom g.unop
        omega
      have hX : X.unop ≠ 0 := by
        have hle : Y.unop ≤ X.unop := leOfHom f.unop
        omega
      simp [hZ, hY, hX]

/-- `nonconstantSheafPresheaf` takes genuinely different values at `0` and `1`. -/
example : ¬ Nonempty (nonconstantSheafPresheaf.obj (op 0) ≃ nonconstantSheafPresheaf.obj (op 1)) := by
  rintro ⟨e⟩
  have hsub : Subsingleton (nonconstantSheafPresheaf.obj (op 0)) := by
    change Subsingleton PUnit; infer_instance
  have h : e.symm (true : Bool) = e.symm (false : Bool) := Subsingleton.elim _ _
  exact (by decide : (true : Bool) ≠ false) (e.symm.injective h)

/-- `nonconstantSheafPresheaf` is a sheaf for `openAtOneTopology`. -/
theorem isSheaf_nonconstantSheafPresheaf :
    Presheaf.IsSheaf openAtOneTopology nonconstantSheafPresheaf := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro X S hS f hf
  by_cases hX : X = 0
  · subst hX
    have : Subsingleton (nonconstantSheafPresheaf.obj (op 0)) := by
      change Subsingleton PUnit; infer_instance
    refine ⟨PUnit.unit, fun Y g hg ↦ ?_, fun y _ ↦ Subsingleton.elim y PUnit.unit⟩
    have hY0 : Y = 0 := by
      have hle : Y ≤ 0 := leOfHom g
      omega
    subst hY0
    exact Subsingleton.elim _ _
  · change S ∈ (if X = 0 then Set.univ else {⊤}) at hS
    simp only [hX, ↓reduceIte, Set.mem_singleton_iff] at hS
    subst hS
    refine ⟨f (𝟙 X) trivial, fun Y g hg ↦ ?_, fun y hy ↦ ?_⟩
    · have hc := hf (f₁ := 𝟙 X) (f₂ := g) g (𝟙 Y) trivial hg (by simp)
      simpa using hc
    · have h1 := hy (𝟙 X) trivial
      simpa using h1

/-- The constant presheaf `Bool` is **not** a sheaf for `openAtOneTopology`, showing that the
localization is genuinely nontrivial. -/
theorem not_isSheaf_constBool :
    ¬ Presheaf.IsSheaf openAtOneTopology ((Functor.const (Fin 2)ᵒᵖ).obj Bool) := by
  intro h
  rw [isSheaf_iff_isSheaf_of_type] at h
  have hbot : (⊥ : Sieve (0 : Fin 2)) ∈ openAtOneTopology (0 : Fin 2) := by
    change (⊥ : Sieve (0 : Fin 2)) ∈ (if (0 : Fin 2) = 0 then Set.univ else {⊤})
    simp
  obtain ⟨x, _, huniq⟩ := h ⊥ hbot (fun _ _ hf ↦ False.elim hf)
    (fun _ _ _ _ _ _ _ h₁ _ _ ↦ False.elim h₁)
  have htrue : true = x := huniq true (fun _ _ hf ↦ False.elim hf)
  have hfalse : false = x := huniq false (fun _ _ hf ↦ False.elim hf)
  exact (by decide : (true : Bool) ≠ false) (htrue.trans hfalse.symm)

/-- Automatic accessibility of the set-valued presheaf localization `Sheaf openAtOneTopology (Type 0)`
via HTT Remark 6.1.0.5 (`isAccessible_rightAdjoint_of_isLeftExactPresheafLocalization`,
`isAccessible_localizationEndofunctor_of_isLeftExactPresheafLocalization`, and
`isLocallyPresentable_of_isLeftExactPresheafLocalization`). -/
example :
    Functor.IsAccessible.{0} (sheafToPresheaf openAtOneTopology (Type 0)) ∧
      Functor.IsAccessible.{0}
        (presheafToSheaf openAtOneTopology (Type 0) ⋙
          sheafToPresheaf openAtOneTopology (Type 0)) ∧
      IsLocallyPresentable.{0} (Sheaf openAtOneTopology (Type 0)) := by
  have hadj := sheafificationAdjunction openAtOneTopology (Type 0)
  exact ⟨isAccessible_rightAdjoint_of_isLeftExactPresheafLocalization hadj,
    isAccessible_localizationEndofunctor_of_isLeftExactPresheafLocalization hadj,
    isLocallyPresentable_of_isLeftExactPresheafLocalization
      ⟨Fin 2, inferInstance, presheafToSheaf openAtOneTopology (Type 0),
        sheafToPresheaf openAtOneTopology (Type 0), ⟨hadj⟩, inferInstance, inferInstance,
        inferInstance⟩⟩

/-! ### 2. Moving hypercomplete space-valued presheaf localizations -/

private abbrev PseudoShv : SSet.{1} :=
  (sheavesOfSpace (ULift.{1} (ULift.{0} PseudoSphere)) spaces.{0} : SSet.{1})

private local instance : PseudoShv.Quasicategory := fullSubcategory_quasicategory _

private theorem isInfinityTopos_pseudoShv : IsInfinityTopos.{0, 1} PseudoShv :=
  isInfinityTopos_sheavesOfSpace _

/-- Nontrivial hypercomplete left exact localization of an ∞-topos (the hypercompletion of sheaves
on the infinite pseudosphere, which is strictly smaller than `PseudoShv` since
`hypercompletion PseudoShv ≠ ⊤`): forgetting accessibility and feeding only left exactness +
hypercompleteness into `isAccessibleLeftExactLocalization_of_hypercompletion_eq_top` and
`exists_isKappaContinuousOfSize_and_isInfinityTopos_of_hypercomplete_presheaves` recovers automatic
accessibility and `IsInfinityTopos`. -/
example :
    hypercompletion PseudoShv ≠ ⊤ ∧
      ∃ (C : SSet.{0}) (_ : C.Quasicategory)
        (L : PresheafAmbient.presheaves.{0, 1} C ⟶ (hypercompletion PseudoShv : SSet.{1}))
        (R : (hypercompletion PseudoShv : SSet.{1}) ⟶ PresheafAmbient.presheaves.{0, 1} C),
        IsQuasicategoryLeftAdjoint L R ∧ SimplicialMap.IsFullyFaithful R ∧ IsLeftExact L ∧
        (∃ κ : Cardinal.{0}, IsKappaContinuousOfSize (L ≫ R) κ) ∧
        IsInfinityTopos.{0, 1} (hypercompletion PseudoShv : SSet.{1}) := by
  have hne : hypercompletion PseudoShv ≠ ⊤ :=
    hypercompletion_sheavesOfSpace_pseudoSphere_ne_top.{0}
  let : (hypercompletion PseudoShv : SSet.{1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨L_hyp, hL_hyp⟩ :=
    isInfinityTopos_pseudoShv.exists_accessibleLeftExactLocalization_hypercompletion
  have hHyp : hypercompletion (hypercompletion PseudoShv : SSet.{1}) = ⊤ :=
    isInfinityTopos_pseudoShv.hypercompletion_hypercompletion_eq_top
  -- Re-derive accessibility from left exactness + hypercompleteness alone:
  have hAcc : IsAccessibleLeftExactLocalization (hypercompleteObjects PseudoShv) L_hyp :=
    isAccessibleLeftExactLocalization_of_hypercompletion_eq_top isInfinityTopos_pseudoShv
      hL_hyp.adjunction hL_hyp.leftExact hHyp
  -- Compose with the presheaf presentation of `PseudoShv` and apply the presheaf theorem:
  obtain ⟨C, hC, L₀, R₀, hAdj₀, hR₀, hLex₀, -⟩ := isInfinityTopos_pseudoShv
  let : C.Quasicategory := hC
  let L := L₀ ≫ L_hyp
  let R := (fullSubcategory PseudoShv (hypercompleteObjects PseudoShv)).ι ≫ R₀
  have hAdj : IsQuasicategoryLeftAdjoint L R :=
    isQuasicategoryLeftAdjoint_comp L₀ L_hyp R₀ _ hAdj₀ hAcc.adjunction
  have hR : SimplicialMap.IsFullyFaithful R :=
    (isFullyFaithful_fullSubcategory_ι (hypercompleteObjects PseudoShv)).comp hR₀
  have hLex : IsLeftExact L := hLex₀.comp hAcc.leftExact
  have hRes := exists_isKappaContinuousOfSize_and_isInfinityTopos_of_hypercomplete_presheaves
    hAdj hR hLex hHyp
  exact ⟨hne, C, hC, L, R, hAdj, hR, hLex, hRes.1, hRes.2⟩

/-- Direct instantiation of
`exists_isKappaContinuousOfSize_and_isInfinityTopos_of_hypercomplete_printedPresheaves` on the
moving (non-discrete) presheaf ∞-category `presheaves Δ[1]`. -/
example :
    (∃ κ : Cardinal.{0}, IsKappaContinuousOfSize (𝟙 (presheaves (Δ[1] : SSet.{0})) ≫
      𝟙 (presheaves (Δ[1] : SSet.{0}))) κ) ∧
    IsInfinityTopos.{0, 1} (presheaves (Δ[1] : SSet.{0})) := by
  let : (presheaves (Δ[1] : SSet.{0})).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact exists_isKappaContinuousOfSize_and_isInfinityTopos_of_hypercomplete_printedPresheaves
    (L := 𝟙 _) (R := 𝟙 _)
    (isQuasicategoryLeftAdjoint_of_iso (Iso.refl _))
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso (𝟙 _))).1
    (isLeftExact_of_isIso (𝟙 _))
    (hypercompletion_presheaves_eq_top (Δ[1] : SSet.{0}))

end

end HigherToposTheory.Examples.HypercompletePresheafLocalizations
