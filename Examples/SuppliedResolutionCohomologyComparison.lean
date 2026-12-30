module

import HigherToposTheory.Chapter7.SuppliedResolutionCohomologyComparison

/-!
# Examples for HTT Remark 7.2.2.17 on a supplied resolution

Witnesses for `HigherToposTheory.Chapter7.SuppliedResolutionCohomologyComparison` on the
terminal-free site `(B C₂, ⊥)` with the constant sheaf `𝔽₂`, the control case proposed in
u9lyfish's review notes on Hub #4631.

1. `bc2SuppliedResolution` is a supplied one-step resolution `𝔽₂ ⟶ I ⟶ J`. It is built from an
   embedding into an injective sheaf and a chosen cokernel, not as the truncation of a full
   injective resolution.
2. `bc2_supplied_fibrantReplacement_nonempty`: the hypotheses of the three clauses can be met.
3. `bc2_supplied_nontrivial`: for every fibrant replacement `Ff` of the Dold–Kan presheaf of that
   resolution, `[1, θ(Ff)]` has at least two elements, because `H¹(B C₂; 𝔽₂) ≠ 0`.
4. `bc2_supplied_exists_sections_ne`: two global sections of `J` give different maps `1 ⟶ θ(Ff)`.
5. `bc2_supplied_globalSections_not_surjective`: the epimorphism of sheaves `I ⟶ J` is not
   surjective on global sections. The resolution is exact as a complex of sheaves while its
   global sections are not, which is the content of clause (3).
6. `bc2_split_middle_not_injective`: clause (3) fails for a short exact sequence whose middle
   term is not injective. For the split sequence `𝔽₂ ⟶ 𝔽₂ ⊞ 𝔽₂ ⟶ 𝔽₂` the cokernel of global
   sections vanishes while `H¹` does not, so the middle term is not injective.
-/

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra
open HigherToposTheory
open HigherToposTheory.LocalModelStructure
open HigherToposTheory.ClassicalSheafCohomologyComplete
open HigherToposTheory.SheafCohomologyInjectiveComparison
open HigherToposTheory.ToposClassicalCohomologyComparison
open HigherToposTheory.SuppliedResolutionCohomologyComparison
open scoped Simplicial

namespace Examples.SuppliedResolutionCohomologyComparison

noncomputable section

attribute [local instance] kanQuillenModelCategory

/-- The short complex `𝔽₂ ⟶ I ⟶ I / 𝔽₂` for the chosen injective hull `I` of the constant sheaf
`𝔽₂` on `B C₂`. -/
def bc2ShortComplex : ShortComplex (Sheaf (⊥ : GrothendieckTopology BC2) AddCommGrpCat.{0}) :=
  ShortComplex.mk (Injective.ι bc2ConstZMod2) (cokernel.π (Injective.ι bc2ConstZMod2)) (by simp)

theorem bc2ShortComplex_shortExact : bc2ShortComplex.ShortExact where
  exact := ShortComplex.exact_cokernel _
  mono_f := inferInstanceAs (Mono (Injective.ι bc2ConstZMod2))
  epi_g := inferInstanceAs (Epi (cokernel.π (Injective.ι bc2ConstZMod2)))

/-- A supplied one-step resolution `𝔽₂ ⟶ I ⟶ J` with `I` injective. -/
def bc2SuppliedResolution : TruncatedInjectiveResolution bc2ConstZMod2 0 :=
  .base bc2ShortComplex bc2ShortComplex_shortExact rfl
    (inferInstanceAs (Injective (Injective.under bc2ConstZMod2)))

/-- An injective model structure and a fibrant replacement of the Dold–Kan presheaf of the
supplied resolution exist. -/
theorem bc2_supplied_fibrantReplacement_nonempty :
    ∃ (I : ModelCategory (BC2ᵒᵖ ⥤ SSet.{0}))
      (_ : letI := I; cofibrations (BC2ᵒᵖ ⥤ SSet.{0}) = injectiveCofibrations BC2ᵒᵖ SSet.{0})
      (_ : letI := I; weakEquivalences (BC2ᵒᵖ ⥤ SSet.{0}) = diagramWeakEquivalences BC2ᵒᵖ SSet.{0})
      (Ff : BC2ᵒᵖ ⥤ SSet.{0}) (_ : LocalModelStructure.BifibrantFor I Ff)
      (j : suppliedResolutionPresheaf ⊥ bc2SuppliedResolution ⟶ Ff),
      diagramWeakEquivalences BC2ᵒᵖ SSet.{0} j := by
  obtain ⟨I, hIcof, hIw⟩ := exists_injectivePresheafModel BC2
  obtain ⟨Ff, hFf, j, hj⟩ := exists_suppliedResolution_fibrantReplacement
    (⊥ : GrothendieckTopology BC2) I hIcof hIw bc2SuppliedResolution
  exact ⟨I, hIcof, hIw, Ff, hFf, j, hj⟩

section

variable (I : ModelCategory (BC2ᵒᵖ ⥤ SSet.{0}))
  (hIcof : letI := I; cofibrations (BC2ᵒᵖ ⥤ SSet.{0}) = injectiveCofibrations BC2ᵒᵖ SSet.{0})
  (hIw : letI := I; weakEquivalences (BC2ᵒᵖ ⥤ SSet.{0}) = diagramWeakEquivalences BC2ᵒᵖ SSet.{0})
  {Ff : BC2ᵒᵖ ⥤ SSet.{0}} (hFf : LocalModelStructure.BifibrantFor I Ff)
  (j : suppliedResolutionPresheaf ⊥ bc2SuppliedResolution ⟶ Ff)
  (hj : diagramWeakEquivalences BC2ᵒᵖ SSet.{0} j)

/-- `[1, θ(Ff)]` is nontrivial for every fibrant replacement of the supplied resolution. -/
theorem bc2_supplied_nontrivial :
    letI := (isInfinityTopos_siteSheafTopos
      (⊥ : GrothendieckTopology BC2)).connectivityAmbient.quasicategory
    Nontrivial (HomotopyCategory.mk (siteTerminalVertex ⊥ I hIcof hIw) ⟶
      HomotopyCategory.mk
        (⟨(injectivePresheafComparison BC2 I hIcof hIw).app (op ⦋0⦌)
            (strictBifibrantVertex I Ff hFf),
          mem_siteSheafTopos_suppliedResolution_fibrantReplacement ⊥ I hIcof hIw
            bc2SuppliedResolution hFf j hj⟩ :
            (siteSheafTopos (⊥ : GrothendieckTopology BC2)) _⦋0⦌)) :=
  have := bc2_H1_nontrivial
  (suppliedResolutionGlobalSectionsEquivSheafH ⊥ I hIcof hIw
    bc2SuppliedResolution hFf j hj).nontrivial

/-- Two global sections of `J` represent different maps `1 ⟶ θ(Ff)`. -/
theorem bc2_supplied_exists_sections_ne :
    ∃ y₁ y₂ : ((arbitrarySiteGlobalSectionsFunctor (⊥ : GrothendieckTopology BC2)).obj
        bc2SuppliedResolution.tailObj : AddCommGrpCat.{0}),
      siteSheafGlobalElement ⊥ I hIcof hIw hFf
          (mem_siteSheafTopos_suppliedResolution_fibrantReplacement ⊥ I hIcof hIw
            bc2SuppliedResolution hFf j hj)
          (suppliedResolutionSection ⊥ bc2SuppliedResolution y₁ ≫ j) ≠
        siteSheafGlobalElement ⊥ I hIcof hIw hFf
          (mem_siteSheafTopos_suppliedResolution_fibrantReplacement ⊥ I hIcof hIw
            bc2SuppliedResolution hFf j hj)
          (suppliedResolutionSection ⊥ bc2SuppliedResolution y₂ ≫ j) := by
  obtain ⟨α, β, hαβ⟩ := (bc2_supplied_nontrivial I hIcof hIw hFf j hj).exists_pair_ne
  obtain ⟨y₁, rfl⟩ := exists_suppliedResolutionSection_eq ⊥ I hIcof hIw
    bc2SuppliedResolution hFf j hj α
  obtain ⟨y₂, rfl⟩ := exists_suppliedResolutionSection_eq ⊥ I hIcof hIw
    bc2SuppliedResolution hFf j hj β
  exact ⟨y₁, y₂, hαβ⟩

end

/-- If the map on global sections of the last differential of a one-step resolution of `𝔽₂` on
`B C₂` were surjective, `H¹(B C₂; 𝔽₂)` would vanish. -/
theorem bc2_globalSections_lastMap_not_surjective
    (R : TruncatedInjectiveResolution bc2ConstZMod2 0) :
    ¬ Function.Surjective
      ((arbitrarySiteGlobalSectionsFunctor (⊥ : GrothendieckTopology BC2)).map R.lastMap) := by
  intro hsurj
  have hsub : Subsingleton (cokernel ((arbitrarySiteGlobalSectionsFunctor
      (⊥ : GrothendieckTopology BC2)).map R.lastMap) : AddCommGrpCat.{0}) := by
    refine ⟨fun a b ↦ ?_⟩
    have hzero : ∀ c : (cokernel ((arbitrarySiteGlobalSectionsFunctor
        (⊥ : GrothendieckTopology BC2)).map R.lastMap) : AddCommGrpCat.{0}), c = 0 := by
      intro c
      obtain ⟨y, rfl⟩ := (AddCommGrpCat.epi_iff_surjective
        (cokernel.π ((arbitrarySiteGlobalSectionsFunctor
          (⊥ : GrothendieckTopology BC2)).map R.lastMap))).1 inferInstance c
      obtain ⟨x, rfl⟩ := hsurj y
      rw [← ConcreteCategory.comp_apply, cokernel.condition]
      rfl
    rw [hzero a, hzero b]
  have hH : Subsingleton (Sheaf.H bc2ConstZMod2 1) :=
    ((forget AddCommGrpCat.{0}).mapIso
      (sheafCohomologyIsoCokernel_arbitrarySite ⊥ R)).toEquiv.subsingleton
  exact not_subsingleton_iff_nontrivial.2 bc2_H1_nontrivial hH

/-- The epimorphism `I ⟶ J` of the supplied resolution is not surjective on global sections. -/
theorem bc2_supplied_globalSections_not_surjective :
    Epi bc2SuppliedResolution.lastMap ∧
      ¬ Function.Surjective ((arbitrarySiteGlobalSectionsFunctor
        (⊥ : GrothendieckTopology BC2)).map bc2SuppliedResolution.lastMap) :=
  ⟨bc2ShortComplex_shortExact.epi_g, bc2_globalSections_lastMap_not_surjective _⟩

/-- **Injectivity is used.** The split short exact sequence `𝔽₂ ⟶ 𝔽₂ ⊞ 𝔽₂ ⟶ 𝔽₂` has a
surjective second map on global sections, so its middle term is not injective: otherwise it
would be a one-step resolution contradicting `bc2_globalSections_lastMap_not_surjective`. -/
theorem bc2_split_middle_not_injective :
    ¬ Injective (bc2ConstZMod2 ⊞ bc2ConstZMod2) := by
  intro hI
  let S : ShortComplex (Sheaf (⊥ : GrothendieckTopology BC2) AddCommGrpCat.{0}) :=
    ShortComplex.mk (biprod.inl : bc2ConstZMod2 ⟶ bc2ConstZMod2 ⊞ bc2ConstZMod2) biprod.snd
      (by simp)
  have hS : S.ShortExact :=
    (ShortComplex.Splitting.ofHasBinaryBiproduct bc2ConstZMod2 bc2ConstZMod2).shortExact
  let R : TruncatedInjectiveResolution bc2ConstZMod2 0 := .base S hS rfl hI
  refine bc2_globalSections_lastMap_not_surjective R fun y ↦ ?_
  refine ⟨(arbitrarySiteGlobalSectionsFunctor (⊥ : GrothendieckTopology BC2)).map
    (biprod.inr : bc2ConstZMod2 ⟶ bc2ConstZMod2 ⊞ bc2ConstZMod2) y, ?_⟩
  change ((arbitrarySiteGlobalSectionsFunctor (⊥ : GrothendieckTopology BC2)).map biprod.snd)
    (((arbitrarySiteGlobalSectionsFunctor (⊥ : GrothendieckTopology BC2)).map biprod.inr) y) = y
  rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, biprod.inr_snd,
    CategoryTheory.Functor.map_id]
  rfl

end

end Examples.SuppliedResolutionCohomologyComparison
