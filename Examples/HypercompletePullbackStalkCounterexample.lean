import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter6.HypercompletePullbackStalkCounterexample
import HigherToposTheory.Chapter6.HypercompleteStalkObstruction
import HigherToposTheory.Chapter7.CellLikeProperMorphisms
import HigherToposTheory.Chapter7.ProperTopologicalMaps

/-!
# Examples for HTT Remark 6.5.4.9 (pullback-coefficient counterexample)

Demonstrates the complete statement of
[HTT Remark 6.5.4.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=705)
(April 9, 2017, printed p. 687) using the exported theorems of
`HigherToposTheory.Chapter6.HypercompletePullbackStalkCounterexample` and
`HigherToposTheory.Chapter6.HypercompleteStalkObstruction`:

1. **Moving-point fiber geometry & non-trivial collapse**: For every moving point
   `y : SlabQuotientU`, the fiber `slabQuotientMap ⁻¹' {y}` is contractible
   (`contractibleSpace_slabQuotientMap_preimage`) and has trivial sheaf shape
   (`hasTrivialSheafShape_slabQuotientMap_preimage`). The fiber over `slabPoint` contains two
   distinct points of `slabSet` (`q₀ = 1/3` and `q₀ = 2/3` at `t = 0`), whereas the fiber over an
   off-slab image point (`q = 0, t = 1`) is a singleton (`slabQuotientMap_inj_of_notMem_slabSet`),
   witnessing that `slabQuotientMap` is a non-trivial proper quotient.
2. **Ordinary positive cell-like contrast on the exact same map `p`**: On
   `p = slabQuotientMapU : ULift (Q × [0, 1]) ⟶ ULift Y`, the ordinary geometric morphism `p_*` is
   proper (`isProperGeometricMorphism_slabQuotientMap`) and the ordinary pullback `p^*` is fully
   faithful (`isFullyFaithful_sheafPullback_slabQuotientMap`), so for every moving sheaf
   `F' ∈ Shv(ULift Y)` the ordinary unit `F' ⟶ p_* p^* F'` is an isomorphism.
3. **Hypercomplete stalkwise detection and pullback identification**: `Shv(ULift Y)^∧` has enough
   points (`hasEnoughPoints_hypercompletion_sheavesOfSpace`), hypercomplete left adjoints `pL` and
   `jL` exist (`exists_inverseImage_hypercompleteSheafDirectImage`), and on
   `F = pullbackCounterexampleSheaf ∈ Shv(ULift Y)^∧` we have `pL F ≅ counterexampleSheafHyp`
   (`nonempty_iso_hypercompletePullback_counterexampleSheaf`), contractible stalk `F_y`
   (`isFinal_stalk_pullbackCounterexampleSheaf`), contractible fiber global sections
   `Γ(X_y, (pL F)|_{X_y}^∧)` (`isFinal_fiberGlobalSections_pullbackCounterexampleSheaf`), and
   non-subsingleton `π₀((p_*^∧ (pL F))_y)`
   (`not_subsingleton_π₀_stalk_pushforward_pullbackCounterexampleSheaf`).
4. **Full negative contrast (HTT Remark 6.5.4.9)**: Invokes
   `hypercompletePullbackStalkCounterexample` to witness simultaneously that `(p_*^∧ (pL F))_y` is
   not isomorphic in `h(𝒮)` to `Γ(X_y, (pL F)|_{X_y}^∧)`, that the hypercomplete unit `u_F` fails
   on stalks at `y = slabPointU` and globally, and that `adjp.unit` is not an isomorphism.
-/

open CategoryTheory Opposite SSet TopologicalSpace
open HigherToposTheory
open HigherToposTheory.HypercompletePullbackStalkCounterexample
open HigherToposTheory.HypercompleteStalkObstruction
open HigherToposTheory.ProperBaseChangeCounterexample
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.CellLikeProperMorphisms
open scoped Simplicial unitInterval

universe u

namespace HigherToposTheory.HypercompletePullbackStalkCounterexampleExamples

/-! ### 1. Moving-point fiber contractibility and non-trivial slab collapse -/

/-- For every moving point `y` of the compact metrizable quotient `SlabQuotientU`, the fiber
`slabQuotientMap ⁻¹' {y}` is contractible and has trivial sheaf shape; moreover, the fiber over
`slabPoint` is non-subsingleton while an off-slab fiber is a singleton. -/
example (y : SlabQuotientU.{u}) :
    ContractibleSpace (slabQuotientMap.{u} ⁻¹' {y} : Set TotalSpaceU.{u}) ∧
    HasTrivialSheafShape (ULift.{u + 1} (slabQuotientMap.{u} ⁻¹' {y} : Set TotalSpaceU.{u})) ∧
    (∃ x₁ x₂ : (slabQuotientMap.{u} ⁻¹' {slabPoint.{u}} : Set TotalSpaceU.{u}), x₁ ≠ x₂) ∧
    (∃ y₀ : SlabQuotientU.{u}, y₀ ≠ slabPoint.{u} ∧
      Subsingleton (slabQuotientMap.{u} ⁻¹' {y₀} : Set TotalSpaceU.{u})) := by
  refine ⟨contractibleSpace_slabQuotientMap_preimage y,
    hasTrivialSheafShape_slabQuotientMap_preimage y, ?_, ?_⟩
  · let qL : HilbertCube := fun _ ↦ ⟨1 / 3, by norm_num, by norm_num⟩
    let qR : HilbertCube := fun _ ↦ ⟨2 / 3, by norm_num, by norm_num⟩
    let x₁ : TotalSpaceU.{u} := (ULift.up qL, ULift.up (0 : unitInterval))
    let x₂ : TotalSpaceU.{u} := (ULift.up qR, ULift.up (0 : unitInterval))
    have hx₁ : slabQuotientMap.{u} x₁ = slabPoint.{u} :=
      (slabQuotientMap_eq_slabPoint_iff x₁).2 ⟨le_refl _, by norm_num, rfl⟩
    have hx₂ : slabQuotientMap.{u} x₂ = slabPoint.{u} :=
      (slabQuotientMap_eq_slabPoint_iff x₂).2 ⟨by norm_num, le_refl _, rfl⟩
    refine ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩, fun heq ↦ ?_⟩
    have hq : (qL 0 : ℝ) = (qR 0 : ℝ) :=
      congrArg (fun p : (slabQuotientMap.{u} ⁻¹' {slabPoint.{u}} : Set TotalSpaceU.{u}) ↦
        (p.1.1.down 0 : ℝ)) heq
    norm_num [qL, qR] at hq
  · let xOff : TotalSpaceU.{u} := (ULift.up (fun _ ↦ (0 : unitInterval)), ULift.up (1 : unitInterval))
    have hnot : xOff ∉ slabSet.{u} := by
      intro h
      have h10 : (1 : ℝ) = 0 := congrArg Subtype.val h.2.2
      norm_num at h10
    have hne : slabQuotientMap.{u} xOff ≠ slabPoint.{u} :=
      fun h ↦ hnot ((slabQuotientMap_eq_slabPoint_iff xOff).1 h)
    refine ⟨slabQuotientMap.{u} xOff, hne, ⟨fun a b ↦ Subtype.ext ?_⟩⟩
    have ha : a.1 ∉ slabSet.{u} := fun h ↦
      hne (a.2.symm.trans ((slabQuotientMap_eq_slabPoint_iff a.1).2 h))
    exact slabQuotientMap_inj_of_notMem_slabSet ha (a.2.trans b.2.symm)

/-! ### 2. Ordinary positive contrast on the exact same map `slabQuotientMapU` -/

/-- On `p = slabQuotientMapU`, the ordinary geometric morphism `p_*` is proper and the ordinary
inverse image `p^*` is fully faithful, so the ordinary unit `F' ⟶ p_* p^* F'` is an isomorphism
for every moving ordinary sheaf `F' ∈ Shv(ULift Y)`. -/
example
    (F' : (sheavesOfSpace (ULift.{u + 1} SlabQuotientU.{u}) spaces.{u} :
      SSet.{u + 1}).HomotopyCategory) :
    IsProperMap slabQuotientMap.{u} ∧
    Function.Surjective slabQuotientMap.{u} ∧
    IsProperGeometricMorphism (sheafGeometricMorphism slabQuotientMapU.{u}) ∧
    SimplicialMap.IsFullyFaithful (sheafPullback slabQuotientMapU.{u}) ∧
    ∀ (adjp : SSet.mapHomotopyCategory (sheafPullback slabQuotientMapU.{u}) ⊣
        SSet.mapHomotopyCategory (sheafDirectImage slabQuotientMapU.{u} spaces.{u})),
      IsIso (adjp.unit.app F') :=
  ⟨isProperMap_slabQuotientMap.{u},
   surjective_slabQuotientMap.{u},
   isProperGeometricMorphism_slabQuotientMap.{u},
   isFullyFaithful_sheafPullback_slabQuotientMap.{u},
   fun adjp ↦
     ((sheafPullback_isLeftAdjoint slabQuotientMapU.{u}).isFullyFaithful_iff_isIso_unit adjp).1
       isFullyFaithful_sheafPullback_slabQuotientMap.{u} F'⟩

/-! ### 3. Hypercomplete stalkwise detection and pullback-sheaf identification -/

/-- On the hypercompletion `Shv(ULift Y)^∧`, left adjoints `pL` and `jL` exist, and on
`F = pullbackCounterexampleSheaf`: `pL F ≅ counterexampleSheafHyp`, `F_y` is final,
`Γ(X_y, (pL F)|_{X_y}^∧)` is final, and `π₀((p_*^∧ (pL F))_y)` is not a subsingleton. -/
example :
    HasEnoughPoints (hypercompletion (sheavesOfSpace (ULift.{u + 1} SlabQuotientU.{u}) spaces.{u} :
      SSet.{u + 1}) : SSet.{u + 1}) ∧
    LeanFormalizations.Quasicategories.IsFinal spaces.{u}
      ((hypercompletePointOfSpace slabPointU.{u}).inverseImage.app (op ⦋0⦌)
        pullbackCounterexampleSheaf.{u}) ∧
    ∃ (pL : (hypercompletion (sheavesOfSpace (ULift.{u + 1} SlabQuotientU.{u}) spaces.{u} :
          SSet.{u + 1})).toSSet.HomotopyCategory ⥤
        (hypercompletion (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} :
          SSet.{u + 1})).toSSet.HomotopyCategory)
      (_ : pL ⊣ SSet.mapHomotopyCategory (hypercompleteSheafDirectImage slabQuotientMapU.{u}))
      (jL : (hypercompletion (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} :
          SSet.{u + 1})).toSSet.HomotopyCategory ⥤
        (hypercompletion (sheavesOfSpace (ULift.{u + 1} SlabFiberU.{u}) spaces.{u} :
          SSet.{u + 1})).toSSet.HomotopyCategory)
      (_ : jL ⊣ SSet.mapHomotopyCategory (hypercompleteSheafDirectImage slabFiberInclU.{u})),
      Nonempty (pL.obj (HomotopyCategory.mk pullbackCounterexampleSheaf.{u}) ≅
        HomotopyCategory.mk counterexampleSheafHyp.{u}) ∧
      LeanFormalizations.Quasicategories.IsFinal spaces.{u}
        ((hypercompletionInclusion (sheavesOfSpace (ULift.{u + 1} SlabFiberU.{u}) spaces.{u} :
            SSet.{u + 1}) ≫ sheafGlobalSections (ULift.{u + 1} SlabFiberU.{u}) spaces.{u}).app
          (op ⦋0⦌) (HomotopyCategory.objEquiv
            (jL.obj (pL.obj (HomotopyCategory.mk pullbackCounterexampleSheaf.{u}))))) ∧
      ¬ Subsingleton (spacesπ₀.obj
        ((SSet.mapHomotopyCategory (hypercompletePointOfSpace slabPointU.{u}).inverseImage).obj
          ((SSet.mapHomotopyCategory (hypercompleteSheafDirectImage slabQuotientMapU.{u})).obj
            (pL.obj (HomotopyCategory.mk pullbackCounterexampleSheaf.{u}))))) := by
  let : (hypercompletion (sheavesOfSpace (ULift.{u + 1} SlabQuotientU.{u}) spaces.{u} :
      SSet.{u + 1}) : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (hypercompletion (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} :
      SSet.{u + 1}) : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (hypercompletion (sheavesOfSpace (ULift.{u + 1} SlabFiberU.{u}) spaces.{u} :
      SSet.{u + 1}) : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨Lp, hLp, -⟩ := exists_inverseImage_hypercompleteSheafDirectImage slabQuotientMapU.{u}
  obtain ⟨Lj, hLj, -⟩ := exists_inverseImage_hypercompleteSheafDirectImage slabFiberInclU.{u}
  obtain ⟨adjp⟩ := hLp.nonempty_adjunction
  obtain ⟨adjA⟩ := hLj.nonempty_adjunction
  exact ⟨hasEnoughPoints_hypercompletion_sheavesOfSpace _,
    isFinal_stalk_pullbackCounterexampleSheaf.{u},
    SSet.mapHomotopyCategory Lp, adjp, SSet.mapHomotopyCategory Lj, adjA,
    nonempty_iso_hypercompletePullback_counterexampleSheaf adjp,
    isFinal_fiberGlobalSections_pullbackCounterexampleSheaf adjp adjA,
    not_subsingleton_π₀_stalk_pushforward_pullbackCounterexampleSheaf adjp⟩

/-! ### 4. Full negative contrast: HTT Remark 6.5.4.9 on a pullback sheaf `(p^*)^∧ F` -/

/-- Direct witness of the full HTT Remark 6.5.4.9 pullback-coefficient counterexample:
for every hypercomplete pullback `pL` and fiber restriction `jL`, `(p_*^∧ (pL F))_y` is not
isomorphic in `h(𝒮)` to `Γ(X_y, (pL F)|_{X_y}^∧)`, the unit stalk `(u_F)_y` fails to be an
isomorphism, and the global hypercomplete unit `adjp.unit` is not an isomorphism. -/
example
    {pL : (hypercompletion (sheavesOfSpace (ULift.{u + 1} SlabQuotientU.{u}) spaces.{u} :
        SSet.{u + 1})).toSSet.HomotopyCategory ⥤
      (hypercompletion (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} :
        SSet.{u + 1})).toSSet.HomotopyCategory}
    (adjp : pL ⊣ SSet.mapHomotopyCategory (hypercompleteSheafDirectImage slabQuotientMapU.{u}))
    {jL : (hypercompletion (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} :
        SSet.{u + 1})).toSSet.HomotopyCategory ⥤
      (hypercompletion (sheavesOfSpace (ULift.{u + 1} SlabFiberU.{u}) spaces.{u} :
        SSet.{u + 1})).toSSet.HomotopyCategory}
    (adjA : jL ⊣ SSet.mapHomotopyCategory (hypercompleteSheafDirectImage slabFiberInclU.{u})) :
    (IsIso (adjp.unit.app (HomotopyCategory.mk pullbackCounterexampleSheaf.{u})) ↔
      ∀ y : ULift.{u + 1} SlabQuotientU.{u},
        IsIso ((SSet.mapHomotopyCategory (hypercompletePointOfSpace y).inverseImage).map
          (adjp.unit.app (HomotopyCategory.mk pullbackCounterexampleSheaf.{u})))) ∧
    ¬ IsIso ((SSet.mapHomotopyCategory (hypercompletePointOfSpace slabPointU.{u}).inverseImage).map
      (adjp.unit.app (HomotopyCategory.mk pullbackCounterexampleSheaf.{u}))) ∧
    ¬ IsIso (adjp.unit.app (HomotopyCategory.mk pullbackCounterexampleSheaf.{u})) ∧
    ¬ IsIso adjp.unit ∧
    IsEmpty
      ((SSet.mapHomotopyCategory (hypercompletePointOfSpace slabPointU.{u}).inverseImage).obj
          ((SSet.mapHomotopyCategory (hypercompleteSheafDirectImage slabQuotientMapU.{u})).obj
            (pL.obj (HomotopyCategory.mk pullbackCounterexampleSheaf.{u}))) ≅
        (SSet.mapHomotopyCategory
          (hypercompletionInclusion (sheavesOfSpace (ULift.{u + 1} SlabFiberU.{u}) spaces.{u} :
            SSet.{u + 1}) ≫ sheafGlobalSections (ULift.{u + 1} SlabFiberU.{u}) spaces.{u})).obj
          (jL.obj (pL.obj (HomotopyCategory.mk pullbackCounterexampleSheaf.{u})))) := by
  have hFull := hypercompletePullbackStalkCounterexample.{u}.2.2.2.2.2.2.2.2 adjp
  exact ⟨hFull.1, hFull.2.2.1, hFull.2.2.2.1, hFull.2.2.2.2.1, hFull.2.2.2.2.2 adjA⟩

end HigherToposTheory.HypercompletePullbackStalkCounterexampleExamples
