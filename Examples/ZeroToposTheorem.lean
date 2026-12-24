import HigherToposTheory.Chapter6.ZeroToposTheorem
import HigherToposTheory.Chapter5.PresheafLimitsColimits
import Examples.ZeroTopoiLocales

/-!
# Moving Examples and Counterexamples for HTT Theorem 6.4.2.1 & Remark 6.4.2.2

1. **Positive 3-element Sierpiński example (`LowerSet (Fin 2)`)**:
   - The 3-element non-Boolean locale `Sierpinski := LowerSet (Fin 2)` (`⊥ < {0} < ⊤`) lifts to a
     presentable `0`-category `X := ulift (nerve Sierpinski)` satisfying **all four** conditions
     `(1)`, `(2)`, `(3)`, `(4)` of HTT Theorem 6.4.2.1 **unconditionally** — witnessing `(2)`
     directly via the presheaf `∞`-topos `Y := presheaves (nerve (Fin 2))`.
2. **Moving Grothendieck topology example on `C = nerve (Fin 2)`**:
   - Comparing the trivial topology `trivialInfinityGrothendieckTopology (nerve (Fin 2))` against the
     dense topology `denseFin2Topology` (where the sieve `{0}` covers `1`) on the **same**
     `0`-category site `nerve (Fin 2)`:
     - Under the trivial topology, the intermediate sieve `LowerSet.Iic (e.symm 0)` is closed
       (3 closed sieves: `⊥ < {0} < ⊤`).
     - Under the dense topology, `{0}` is **not** closed (its closure is `⊤`), collapsing the
       locale of `J`-closed sieves strictly from 3 elements to 2 elements.
3. **Negative control / counterexample (5-element diamond lattice `M₃`)**:
   - `DiamondM3 = {⊥, a, b, c, ⊤}` lifts to a presentable `0`-category (witnessing Remark 6.4.2.2)
     that is **not** a locale, and therefore unconditionally **fails** all four conditions
     `(1)`, `(2)`, `(3)`, `(4)` of HTT Theorem 6.4.2.1.
-/

open CategoryTheory Limits Opposite Order SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.ZeroToposTheoremExamples

noncomputable section

/-! ### 1. Positive non-Boolean moving example: the 3-element Sierpiński locale -/

/-- The 3-element non-Boolean Sierpiński locale `LowerSet (Fin 2)` (`⊥ < {0} < ⊤`). -/
abbrev Sierpinski : Type 0 := LowerSet (Fin 2)

/-- The universe-lifted nerve of the Sierpiński locale in `SSet.{1}`. -/
abbrev sierpinskiSSet : SSet.{1} := (SSet.uliftFunctor.{1, 0}).obj (nerve Sierpinski)

instance : sierpinskiSSet.Quasicategory :=
  (quasicategory_ulift_iff (nerve Sierpinski)).2 inferInstance

/-- `Sierpinski` has 3 distinct elements `⊥ < Iic 0 < ⊤` (genuinely non-Boolean). -/
theorem sierpinski_three_distinct :
    (⊥ : Sierpinski) < LowerSet.Iic (0 : Fin 2) ∧
      LowerSet.Iic (0 : Fin 2) < (⊤ : Sierpinski) := by
  constructor
  · refine lt_of_le_of_ne bot_le fun h ↦ ?_
    have h0 : (0 : Fin 2) ∈ LowerSet.Iic (0 : Fin 2) := LowerSet.mem_Iic_iff.2 le_rfl
    rw [← h] at h0
    exact h0
  · refine lt_of_le_of_ne le_top fun h ↦ ?_
    have h1 : (1 : Fin 2) ∈ (⊤ : Sierpinski) := trivial
    rw [← h] at h1
    exact (by decide : ¬ ((1 : Fin 2) ≤ 0)) h1

theorem sierpinski_isNCategory_zero : IsNCategory 0 sierpinskiSSet :=
  (isNCategory_zero_nerve (ULift.{1} Sierpinski)).of_iso
    (EndpointChain.posetNerveULiftIso Sierpinski).symm

theorem sierpinski_isPresentable : IsPresentableQuasicategory.{0, 1} sierpinskiSSet :=
  (isPresentableQuasicategory_iff_exists_completeLattice sierpinski_isNCategory_zero).2
    ⟨Sierpinski, inferInstance, fun s ↦ ⟨sSup s, isLUB_sSup s⟩, ⟨Iso.refl _⟩⟩

/-- The presheaf quasicategory `presheaves (nerve (Fin 2))` is an `∞`-topos (`IsInfinityTopos`). -/
theorem isInfinityTopos_presheaves_fin2 :
    IsInfinityTopos.{0, 1} (presheaves (nerve (Fin 2))) := by
  let C : SSet.{0} := nerve (Fin 2)
  let eP : presheaves C ≅ PresheafAmbient.presheaves.{0, 1} C :=
    (uliftFunctorSelfIso.{1} (printedPresheaves C)).symm
  let : (PresheafAmbient.presheaves.{0, 1} C).Quasicategory :=
    (quasicategory_ulift_iff (printedPresheaves C)).2 inferInstance
  have hAdj : IsQuasicategoryLeftAdjoint eP.inv eP.hom :=
    isQuasicategoryLeftAdjoint_section_trivial (trivialKanFibrations.of_isIso eP.hom)
      eP.inv eP.inv_hom_id
  have hR : SimplicialMap.IsFullyFaithful eP.hom :=
    ((SimplicialMap.isGeometricEquivalence_iff eP.hom).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences eP.hom
        (categoricalEquivalences.of_isIso eP.hom))).1
  have hL : IsLeftExact eP.inv := isLeftExact_of_isIso eP.inv
  have hCont : IsKappaContinuousOfSize (eP.inv ≫ eP.hom) Cardinal.aleph0.{0} := by
    rw [eP.inv_hom_id]
    refine
      { sourceQuasicategory := inferInstance
        targetQuasicategory := inferInstance
        isRegular := Cardinal.isRegular_aleph0
        exists_colimit := fun {K} _ _ d ↦ by
          obtain ⟨q, hq, hCol⟩ := (exists_limitAndColimitDiagrams_presheaves (d ≫ eP.inv)).2
          refine ⟨q ≫ eP.hom, ?_,
            (isColimitDiagram_comp_iff_of_categoricalEquivalences
              (categoricalEquivalences.of_isIso eP.hom) q).2 hCol⟩
          rw [← Category.assoc, hq, Category.assoc, eP.inv_hom_id, Category.comp_id]
        preserves_colimit := fun _ c hc ↦
          (isColimitDiagram_comp_iff_of_categoricalEquivalences
            (categoricalEquivalences.id_mem _) c).2 hc }
  exact ⟨C, inferInstance, eP.inv, eP.hom, hAdj, hR, hL, ⟨Cardinal.aleph0.{0}, hCont⟩⟩

/-- **Positive witness of all four conditions `(1), (2), (3), (4)` of HTT Theorem 6.4.2.1**
on the 3-element non-Boolean Sierpiński locale `LowerSet (Fin 2)`, proved unconditionally. -/
theorem sierpinski_satisfies_all_four_conditions :
    (∃ (C : SSet.{0}) (_ : C.Quasicategory), IsNCategory 0 C ∧
      AdmitsFiniteColimits C.op ∧
      ∃ (J : InfinityGrothendieckTopology C)
        (e : sierpinskiSSet ⟶ (subterminalGrothendieckSheaves J).toSSet),
        categoricalEquivalences e) ∧
    (∃ (Y : SSet.{1}) (_ : Y.Quasicategory), IsInfinityTopos.{0, 1} Y ∧
      ∃ e : sierpinskiSSet ⟶ (truncatedObjects (-1) Y).toSSet,
        categoricalEquivalences e) ∧
    IsLiteralZeroTopos sierpinskiSSet ∧
    HasSmallUniversalColimits.{1, 0} sierpinskiSSet := by
  have h3 : IsLiteralZeroTopos sierpinskiSSet :=
    isLiteralZeroTopos_iff_exists_locale.2
      ⟨Sierpinski, inferInstance, Order.Frame.isLocale Sierpinski,
        𝟙 sierpinskiSSet, categoricalEquivalences.id_mem _⟩
  have h1 := exists_subterminalGrothendieckSheaves_of_isLiteralZeroTopos h3
  have h4 := (hasSmallUniversalColimits_iff_isLiteralZeroTopos_of_presentable_zeroCat
    sierpinski_isNCategory_zero sierpinski_isPresentable).2 h3
  -- Witness (2) directly with Y = presheaves (nerve (Fin 2))!
  let C : SSet.{0} := nerve (Fin 2)
  let eIso : InfinitySieve C ≃o Sierpinski :=
    (InfinitySieve.lowerSetOrderIso C).trans
      { toFun := fun L ↦ ⟨(nerveSieveSupportOrderIso (Fin 2)) '' (L : Set (SieveSupport C)),
          by
            rintro a b hab ⟨x, hx, rfl⟩
            refine ⟨(nerveSieveSupportOrderIso (Fin 2)).symm b, ?_,
              (nerveSieveSupportOrderIso (Fin 2)).apply_symm_apply b⟩
            exact L.lower' ((nerveSieveSupportOrderIso (Fin 2)).map_rel_iff.1
              (by simpa only [OrderIso.apply_symm_apply] using hab)) hx⟩
        invFun := fun L ↦ ⟨(nerveSieveSupportOrderIso (Fin 2)) ⁻¹' (L : Set (Fin 2)),
          fun a b hab hb ↦ L.lower' ((nerveSieveSupportOrderIso (Fin 2)).monotone hab) hb⟩
        left_inv := fun L ↦ SetLike.ext fun x ↦ by
          change (nerveSieveSupportOrderIso (Fin 2)) x ∈
              (nerveSieveSupportOrderIso (Fin 2)) '' (L : Set (SieveSupport C)) ↔ x ∈ L
          exact (nerveSieveSupportOrderIso (Fin 2)).injective.mem_set_image
        right_inv := fun L ↦ SetLike.ext fun y ↦ by
          change y ∈ (nerveSieveSupportOrderIso (Fin 2)) ''
              ((nerveSieveSupportOrderIso (Fin 2)) ⁻¹' (L : Set (Fin 2))) ↔ y ∈ L
          rw [Set.image_preimage_eq _ (nerveSieveSupportOrderIso (Fin 2)).surjective]
          rfl
        map_rel_iff' := fun {L₁ L₂} ↦ by
          change ((nerveSieveSupportOrderIso (Fin 2)) '' (L₁ : Set (SieveSupport C))) ⊆
              ((nerveSieveSupportOrderIso (Fin 2)) '' (L₂ : Set (SieveSupport C))) ↔
            (L₁ : Set (SieveSupport C)) ⊆ (L₂ : Set (SieveSupport C))
          exact Set.image_subset_image_iff (nerveSieveSupportOrderIso (Fin 2)).injective }
  let eSup : (SubterminalPresheaves C).toSSet ⟶ sierpinskiSSet :=
    presheaves.subterminalSupportMap C ≫
      (EndpointChain.posetNerveULiftIso (InfinitySieve C)).inv ≫
      (SSet.uliftFunctor.{1, 0}).map (NecklaceCubes.nerveIsoOfOrderIso eIso).hom
  have heSup : categoricalEquivalences eSup :=
    categoricalEquivalences.comp_mem _ _ (presheaves.subterminalSupportMap_categoricalEquivalence C)
      (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
        (categoricalEquivalences.of_isIso _))
  obtain ⟨eInv, h12, h21⟩ := (categoricalEquivalences_iff_exists_inverse eSup).1 heSup
  have heInv : categoricalEquivalences eInv :=
    (categoricalEquivalences_iff_exists_inverse eInv).2 ⟨eSup, h21, h12⟩
  have h2 : ∃ (Y : SSet.{1}) (_ : Y.Quasicategory), IsInfinityTopos.{0, 1} Y ∧
      ∃ e : sierpinskiSSet ⟶ (truncatedObjects (-1) Y).toSSet,
        categoricalEquivalences e :=
    ⟨presheaves C, inferInstance, isInfinityTopos_presheaves_fin2, eInv, heInv⟩
  exact ⟨h1, h2, h3, h4⟩

/-! ### 2. Moving Grothendieck topology example on `nerve (Fin 2)` -/

/-- The dense Grothendieck topology on `Fin 2`: a sieve `R` on `x` is covering iff it contains
the unique morphism `0 ⟶ x`. -/
def denseFin2GrothendieckTopology : CategoryTheory.GrothendieckTopology (Fin 2) where
  sieves x := Set.ofPred fun R : Sieve x ↦ R.arrows (homOfLE (Fin.zero_le x))
  top_mem' _ := trivial
  pullback_stable' {x y} R f hR := by
    change R.arrows (homOfLE (Fin.zero_le y) ≫ f)
    have hEq : homOfLE (Fin.zero_le y) ≫ f = homOfLE (Fin.zero_le x) := Subsingleton.elim _ _
    rwa [hEq]
  transitive' {x} S hS R hR := by
    have h0 : R.pullback (homOfLE (Fin.zero_le x)) ∈
        Set.ofPred fun T : Sieve (0 : Fin 2) ↦ T.arrows (homOfLE (Fin.zero_le 0)) := hR hS
    change R.arrows (homOfLE (Fin.zero_le 0) ≫ homOfLE (Fin.zero_le x)) at h0
    have hEq : homOfLE (Fin.zero_le (0 : Fin 2)) ≫ homOfLE (Fin.zero_le x) =
        homOfLE (Fin.zero_le x) := Subsingleton.elim _ _
    rwa [hEq] at h0

/-- The dense ∞-Grothendieck topology on `nerve (Fin 2)`. -/
def denseFin2Topology : InfinityGrothendieckTopology (nerve (Fin 2)) :=
  (infinityGrothendieckTopologyNerveEquiv (Fin 2)).symm denseFin2GrothendieckTopology

/-- On the same `0`-category site `C = nerve (Fin 2)`, the intermediate sieve `{0}` is closed
for the trivial topology (giving 3 subterminal sheaves) but NOT closed for the dense topology
(where `{0}` covers `1`, collapsing the closed sieves to 2 elements). -/
theorem fin2_topologies_move_closed_sieves :
    let C := nerve (Fin 2)
    let L0 : LowerSet (SieveSupport C) := principalLocaleSieve (Fin 2) (0 : Fin 2)
    L0 ∈ Set.range (grothendieckTopologyNucleus (trivialInfinityGrothendieckTopology C)) ∧
    L0 ∉ Set.range (grothendieckTopologyNucleus denseFin2Topology) := by
  intro C L0
  let E := nerveSupportEquiv (Fin 2)
  let e := nerveSieveSupportOrderIso (Fin 2)
  constructor
  · rw [mem_range_grothendieckTopologyNucleus_iff]
    intro c R hR hArrows
    have hTop : sieveEquivObjectSieve c R = ⊤ := hR
    have hRTop : R = ⊤ := (sieveEquivObjectSieve c).injective (hTop.trans (OrderIso.map_top _).symm)
    exact hArrows (𝟙 (HomotopyCategory.mk c)) (by rw [hRTop]; trivial)
  · intro hMem
    have hCl := (mem_range_grothendieckTopologyNucleus_iff denseFin2Topology L0).1 hMem
    let c1 : C _⦋0⦌ := HomotopyCategory.objEquiv (e.symm (1 : Fin 2))
    have hc1 : HomotopyCategory.mk c1 = e.symm (1 : Fin 2) :=
      HomotopyCategory.objEquiv.symm_apply_apply (e.symm (1 : Fin 2))
    have hec1 : e (HomotopyCategory.mk c1) = (1 : Fin 2) := by rw [hc1, e.apply_symm_apply]
    let R : Sieve (HomotopyCategory.mk c1) :=
      { arrows := fun d _ ↦ d ∈ L0
        downward_closed := fun {d₁ d₂} _ hd₁ f ↦ L0.lower' ⟨f⟩ hd₁ }
    have hRCov : sieveEquivObjectSieve c1 R ∈ denseFin2Topology.sieves c1 := by
      change (sieveEquivObjectSieve c1).symm (sieveEquivObjectSieve c1 R) ∈
        ((grothendieckTopologyEquivOfEquivalence E).symm denseFin2GrothendieckTopology)
          (HomotopyCategory.mk c1)
      rw [OrderIso.symm_apply_apply]
      change R.arrows (E.inverse.map (homOfLE (Fin.zero_le _)) ≫
        E.unitInv.app (HomotopyCategory.mk c1))
      change e (e.symm (0 : Fin 2)) ≤ (0 : Fin 2)
      rw [e.apply_symm_apply]
    have h1InL0 : HomotopyCategory.mk c1 ∈ L0 := hCl c1 R hRCov fun _ _ hf ↦ hf
    change e (HomotopyCategory.mk c1) ≤ (0 : Fin 2) at h1InL0
    rw [hec1] at h1InL0
    exact (by decide : ¬ ((1 : Fin 2) ≤ 0)) h1InL0

/-! ### 3. Negative control: 5-element diamond lattice `M₃` (fails all four conditions) -/

/-! The 5-element non-distributive diamond lattice `M₃ = {⊥, a, b, c, ⊤}`, its complete-lattice
structure and `DiamondM3.not_isLocale` are reused from `Examples/ZeroTopoiLocales`. -/

open HigherToposTheory.ZeroTopoiLocalesExamples (DiamondM3)

abbrev diamondM3SSet : SSet.{1} := (SSet.uliftFunctor.{1, 0}).obj (nerve DiamondM3)

instance : diamondM3SSet.Quasicategory :=
  (quasicategory_ulift_iff (nerve DiamondM3)).2 inferInstance

/-- **Negative control (HTT Theorem 6.4.2.1 & Remark 6.4.2.2):** `ulift (nerve DiamondM3)` is a
presentable `0`-category (hence essentially small by Remark 6.4.2.2), yet it unconditionally
**fails** all four conditions `(1)`, `(2)`, `(3)`, `(4)` of Theorem 6.4.2.1. -/
theorem diamondM3_presentable_zeroCat_fails_all_four :
    IsNCategory 0 diamondM3SSet ∧
    IsPresentableQuasicategory.{0, 1} diamondM3SSet ∧
    ¬ (∃ (C : SSet.{0}) (_ : C.Quasicategory), IsNCategory 0 C ∧
        AdmitsFiniteColimits C.op ∧
        ∃ (J : InfinityGrothendieckTopology C)
          (e : diamondM3SSet ⟶ (subterminalGrothendieckSheaves J).toSSet),
          categoricalEquivalences e) ∧
    ¬ (∃ (Y : SSet.{1}) (_ : Y.Quasicategory), IsInfinityTopos.{0, 1} Y ∧
        ∃ e : diamondM3SSet ⟶ (truncatedObjects (-1) Y).toSSet,
          categoricalEquivalences e) ∧
    ¬ IsLiteralZeroTopos diamondM3SSet ∧
    ¬ HasSmallUniversalColimits.{1, 0} diamondM3SSet := by
  have h0 : IsNCategory 0 diamondM3SSet :=
    (isNCategory_zero_nerve (ULift.{1} DiamondM3)).of_iso
      (EndpointChain.posetNerveULiftIso DiamondM3).symm
  have hPres : IsPresentableQuasicategory.{0, 1} diamondM3SSet :=
    (isPresentableQuasicategory_iff_exists_completeLattice h0).2
      ⟨DiamondM3, inferInstance, fun s ↦ ⟨sSup s, isLUB_sSup s⟩, ⟨Iso.refl _⟩⟩
  have hNot4 : ¬ HasSmallUniversalColimits.{1, 0} diamondM3SSet := by
    intro h4
    have h4' : HasSmallUniversalColimits.{1, 0} (nerve (ULift.{1} DiamondM3)) :=
      HasSmallUniversalColimits.of_iso (EndpointChain.posetNerveULiftIso DiamondM3)
        (hasSmallColimitsOfSize_iff_admitsSmallColimits.2 hPres.2) h4
    exact DiamondM3.not_isLocale
      ((hasSmallUniversalColimits_nerve_ulift_iff_isLocale
        (fun s ↦ ⟨sSup s, isLUB_sSup s⟩)).1 h4')
  have hTfae := zeroTopos_unconditional_tfae hPres h0
  have hNot3 : ¬ IsLiteralZeroTopos diamondM3SSet :=
    fun h3 ↦ hNot4 ((hTfae.out 2 3).1 h3)
  have hNot1 : ¬ (∃ (C : SSet.{0}) (_ : C.Quasicategory), IsNCategory 0 C ∧
        AdmitsFiniteColimits C.op ∧
        ∃ (J : InfinityGrothendieckTopology C)
          (e : diamondM3SSet ⟶ (subterminalGrothendieckSheaves J).toSSet),
          categoricalEquivalences e) :=
    fun h1 ↦ hNot3 ((hTfae.out 1 2).1 h1)
  have hNot2 : ¬ (∃ (Y : SSet.{1}) (_ : Y.Quasicategory), IsInfinityTopos.{0, 1} Y ∧
        ∃ e : diamondM3SSet ⟶ (truncatedObjects (-1) Y).toSSet,
          categoricalEquivalences e) :=
    fun h2 ↦ hNot3 (isLiteralZeroTopos_of_exists_infinityTopos h2)
  exact ⟨h0, hPres, hNot1, hNot2, hNot3, hNot4⟩

/-- Remark 6.4.2.2 (first sentence) applied to the diamond: `ulift (nerve DiamondM3)` is
essentially small. -/
theorem diamondM3_isEssentiallySmallQuasicategory :
    IsEssentiallySmallQuasicategory.{0, 1} diamondM3SSet :=
  isEssentiallySmallQuasicategory_of_isPresentableQuasicategory_zero
    diamondM3_presentable_zeroCat_fails_all_four.1
    diamondM3_presentable_zeroCat_fails_all_four.2.1

end

end HigherToposTheory.ZeroToposTheoremExamples
