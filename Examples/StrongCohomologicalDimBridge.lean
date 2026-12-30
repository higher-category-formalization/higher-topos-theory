module

import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter6.KanEilenbergMacLaneDelooping
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.StrongCohomologicalDimBridge
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import all HigherToposTheory.Chapter6.DiscretePresheaves

/-!
# Witnesses for `StrongCohomologicalDimBridge` (HTT Remark 7.2.2.19 ↔ 7.2.2.12 / 7.2.2.18)

Concrete positive witnesses, satisfiability witnesses, and negative controls exercising the
exported theorems of `HigherToposTheory.Chapter7.StrongCohomologicalDimBridge` on actual Book
`∞`-topoi (`spaces.{0}`, `spaces_{/B A₅}`, and `Shv(Spec ℚ⟦X⟧)`):

1. **Positive `∞`-topos bridge on `spaces.{0}` (`n = 0, 1`)**:
   From `HasStrongCohomologicalDimLE spaces.{0} ptObj 0` (via `hasHomotopyDimensionLE_zero_spaces`),
   we apply `hasAbelianCohomologicalDimensionLE_of_hasStrongCohomologicalDimLE`,
   `abelianCohomology_eq_one_of_hasStrongCohomologicalDimLE` (instantiated on `ℤ/2` in degrees `1`
   and `2`), `subsingleton_nonabelianCohomologyOne_of_hasStrongCohomologicalDimLE_zero`
   (instantiated on the nonabelian group objects `S₃ = Equiv.Perm (Fin 3)` and
   `A₅ = alternatingGroup (Fin 5)` in `Grp (Disc spaces.{0})`),
   `hasPointedEMVanishingLE_iff_hasAbelianCohomologicalDimensionLE_of_one_le`,
   `hasPointedEMVanishingLE_zero_iff`, and `hasStrongCohomologicalDimLE_iff_of_isFinal` between two
   distinct final objects (`onePointSpace` and `Δ[0]`).
2. **Negative control at `n = ⊥` (`-1`) in `spaces.{0}`**:
   Using `toposStrongCohomologicalDimLE_bot_iff` and `not_hasAbelianCohomologicalDimensionLE_bot_spaces`,
   `spaces.{0}` fails `ToposCohomologyGroups.HasStrongCohomologicalDimLE spaces.{0} ptObj ⊥`.
3. **Satisfiability witness for `GerbeObstructionClasses` and exact `n = 0, 1, 2` equivalences**:
   We prove `GerbeObstructionClasses spaces.{0} ptObj` explicitly and instantiate
   `hasStrongCohomologicalDimLE_iff_hasAbelianCohomologicalDimensionLE_of_two_le`,
   `hasStrongCohomologicalDimLE_one_iff_of_gerbeObstructionClasses`,
   `hasStrongCohomologicalDimLE_zero_iff_of_gerbeObstructionClasses`, and
   `hasHomotopyDimensionLE_iff_hasAbelianCohomologicalDimensionLE_of_two_le_of_gerbeObstructionClasses`
   on `spaces.{0}`.
4. **Concrete low-degree (`n = 0`) abelian-vs-nonabelian separation via `B A₅` in `spaces.{0}` and
   the slice `∞`-topos `spaces_{/B A₅}`**:
   - In `spaces.{0}`: `classifyingSpace (alternatingGroup (Fin 5))` is a `1`-gerbe whose
     constant-coefficient abelian cohomology `H¹(B A₅; ℤ/2)` is trivial
     (`subsingleton_cohomologySet_classifyingSpace_alternatingFive_of_commGroup`), while nonabelian
     `H¹(B A₅; A₅)` has two distinct elements (`1` vs `id`)
     (`not_subsingleton_cohomologySet_classifyingSpace_alternatingFive_self`).
   - In the genuine slice `∞`-topos `spaces_{/B A₅}`: the universal `A₅`-torsor `Δ[0] ⟶ B A₅`
     is a `0`-gerbe admitting no global section (`not_hasStrongCohomologicalDimLE_zero_slice_alternatingFive`);
     the constant abelian degree-`1` Eilenberg–MacLane object `constClassifyingEMOneEdge A₅ (ℤ/2)`
     has trivial `H¹`, whereas the nonabelian degree-`1` Eilenberg–MacLane object
     `constClassifyingEMOneEdge A₅ A₅` has nontrivial `H¹`, directly refuting both
     `HasPointedEMVanishingLE _ t 0` and `ToposCohomologyGroups.HasStrongCohomologicalDimLE _ t 0`.
5. **Non-spaces `∞`-topos witness (`Shv(Spec ℚ⟦X⟧)` at `n = 0`)**:
   Transferring `HasStrongCohomologicalDimLE (Shv(Spec ℚ⟦X⟧)) t 0` along the bridge gives literal
   `HasAbelianCohomologicalDimensionLE` and nonabelian `H¹` vanishing on `Shv(Spec ℚ⟦X⟧)`.
-/

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory
open HigherToposTheory.AbelianSheafCohomology
open HigherToposTheory.LowDegreeNonabelianCohomologyDim
open HigherToposTheory.StrongCohomologicalDimBridge
open HigherToposTheory.ToposCohomologyGroups
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint arrowVertexOfEdge)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (evaluatedEdge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial PowerSeries

namespace HigherToposTheory.Examples.StrongCohomologicalDimBridge

noncomputable section

/-! ### Setup for `spaces.{0}` -/

private abbrev Disc : Type 1 := discreteObjectsCategory spaces.{0}

private theorem spacesAmbient : ConnectivityAmbient spaces.{0} :=
  isInfinityTopos_spaces.connectivityAmbient

private instance : HasFiniteProducts Disc :=
  spacesAmbient.hasFiniteProducts_discreteObjectsCategory

attribute [local instance] CartesianMonoidalCategory.ofHasFiniteProducts
  BraidedCategory.ofCartesianMonoidalCategory

private abbrev ptObj : spaces.{0} _⦋0⦌ := spaces.ofKan onePointSpace.{0}

private theorem isFinal_ptObj : IsFinal spaces.{0} ptObj :=
  isFinal_onePointSpace.{0}

private def components : Disc ⥤ Type 0 := discreteSpacesπ₀

private instance : components.IsEquivalence :=
  inferInstanceAs discreteSpacesπ₀.{0}.IsEquivalence

private instance : components.Braided := .ofChosenFiniteProducts _

private def discOfType : Type 0 ⥤ Disc := components.inv

private instance : discOfType.IsEquivalence :=
  inferInstanceAs components.inv.IsEquivalence

private instance : discOfType.Braided := .ofChosenFiniteProducts _

private def discGrp (G : Type 0) [Group G] : Grp Disc :=
  discOfType.mapGrp.obj (GrpTypeEquivalenceGrp.inverse.obj (GrpCat.of G))

private def discCommGrp (A : Type 0) [CommGroup A] : CommGrp Disc :=
  discOfType.mapCommGrp.obj (CommGrpTypeEquivalenceCommGrp.inverse.obj (CommGrpCat.of A))

/-! ### 1. Positive `∞`-topos bridge on `spaces.{0}` (`n = 0, 1`) -/

example :
    HasAbelianCohomologicalDimensionLE spaces.{0} isInfinityTopos_spaces ptObj ((0 : ℕ) : WithBot ℕ) ∧
      Subsingleton ((nonabelianCohomologyOneFunctor isInfinityTopos_spaces ptObj).obj
        (discGrp (Equiv.Perm (Fin 3)))) ∧
      Subsingleton ((nonabelianCohomologyOneFunctor isInfinityTopos_spaces ptObj).obj
        (discGrp (alternatingGroup (Fin 5)))) ∧
      (let A := discCommGrp (Multiplicative (ZMod 2));
        letI := abelianCohomologyCommGroup isInfinityTopos_spaces ptObj 1 A;
        ∀ x : abelianCohomologySet isInfinityTopos_spaces ptObj 1 A, x = 1) ∧
      (let A := discCommGrp (Multiplicative (ZMod 2));
        letI := abelianCohomologyCommGroup isInfinityTopos_spaces ptObj 2 A;
        ∀ x : abelianCohomologySet isInfinityTopos_spaces ptObj 2 A, x = 1) := by
  have hstrong : LowDegreeNonabelianCohomologyDim.HasStrongCohomologicalDimLE spaces.{0} ptObj 0 :=
    LowDegreeNonabelianCohomologyDim.hasStrongCohomologicalDimLE_of_hasHomotopyDimensionLE
      isFinal_ptObj (hasHomotopyDimensionLE_zero_spaces isFinal_ptObj)
  exact ⟨hasAbelianCohomologicalDimensionLE_of_hasStrongCohomologicalDimLE
      isInfinityTopos_spaces isFinal_ptObj hstrong,
    subsingleton_nonabelianCohomologyOne_of_hasStrongCohomologicalDimLE_zero
      isInfinityTopos_spaces isFinal_ptObj hstrong (discGrp (Equiv.Perm (Fin 3))),
    subsingleton_nonabelianCohomologyOne_of_hasStrongCohomologicalDimLE_zero
      isInfinityTopos_spaces isFinal_ptObj hstrong (discGrp (alternatingGroup (Fin 5))),
    abelianCohomology_eq_one_of_hasStrongCohomologicalDimLE
      isInfinityTopos_spaces isFinal_ptObj (by decide : 0 < 1) hstrong
      (discCommGrp (Multiplicative (ZMod 2))),
    abelianCohomology_eq_one_of_hasStrongCohomologicalDimLE
      isInfinityTopos_spaces isFinal_ptObj (by decide : 0 < 2) hstrong
      (discCommGrp (Multiplicative (ZMod 2)))⟩

/-- Final-object invariance of `HasStrongCohomologicalDimLE` between `onePointSpace` and `Δ[0]`,
plus exact `n = 0` and `n = 1` pointed-EM characterizations on `spaces.{0}`. -/
example :
    letI : (Δ[0] : SSet.{0}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
    LowDegreeNonabelianCohomologyDim.HasStrongCohomologicalDimLE spaces.{0}
        (spaces.ofKan (KanCat.of (Δ[0] : SSet.{0}))) 0 ∧
      LowDegreeNonabelianCohomologyDim.HasPointedEMVanishingLE spaces.{0} ptObj 1 := by
  let : (Δ[0] : SSet.{0}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  have hstrong : LowDegreeNonabelianCohomologyDim.HasStrongCohomologicalDimLE spaces.{0} ptObj 0 :=
    LowDegreeNonabelianCohomologyDim.hasStrongCohomologicalDimLE_of_hasHomotopyDimensionLE
      isFinal_ptObj (hasHomotopyDimensionLE_zero_spaces isFinal_ptObj)
  refine ⟨(StrongCohomologicalDimBridge.hasStrongCohomologicalDimLE_iff_of_isFinal
      isFinal_ptObj isFinal_standardPoint 0).1 hstrong,
    (hasPointedEMVanishingLE_iff_hasAbelianCohomologicalDimensionLE_of_one_le
      isInfinityTopos_spaces isFinal_ptObj (le_refl 1)).2 ?_⟩
  exact HasAbelianCohomologicalDimensionLE.mono isInfinityTopos_spaces
    (hasAbelianCohomologicalDimensionLE_of_hasStrongCohomologicalDimLE
      isInfinityTopos_spaces isFinal_ptObj hstrong)
    (WithBot.coe_le_coe.2 (Nat.zero_le 1))

/-! ### 2. Negative control at `n = ⊥` (`-1`) in `spaces.{0}` -/

example :
    ¬ ToposCohomologyGroups.HasStrongCohomologicalDimLE spaces.{0} ptObj ⊥ ∧
      ¬ (∀ E : PointedObjectCategory Disc,
        Subsingleton ((pointedSetCohomologyZeroFunctor isInfinityTopos_spaces ptObj isFinal_ptObj).obj E)) := by
  have hNotBot : ¬ ToposCohomologyGroups.HasStrongCohomologicalDimLE spaces.{0} ptObj ⊥ :=
    fun h ↦ not_hasAbelianCohomologicalDimensionLE_bot_spaces isFinal_ptObj
      ((hasAbelianCohomologicalDimensionLE_iff_hasCohomologicalDimLE isInfinityTopos_spaces ⊥).2
        (h.hasCohomologicalDimLE isInfinityTopos_spaces))
  refine ⟨hNotBot, fun h0 ↦ hNotBot ?_⟩
  have hstrong : LowDegreeNonabelianCohomologyDim.HasStrongCohomologicalDimLE spaces.{0} ptObj 0 :=
    LowDegreeNonabelianCohomologyDim.hasStrongCohomologicalDimLE_of_hasHomotopyDimensionLE
      isFinal_ptObj (hasHomotopyDimensionLE_zero_spaces isFinal_ptObj)
  exact (toposStrongCohomologicalDimLE_bot_iff isInfinityTopos_spaces isFinal_ptObj).2
    ⟨h0,
      subsingleton_nonabelianCohomologyOne_of_hasStrongCohomologicalDimLE_zero
        isInfinityTopos_spaces isFinal_ptObj hstrong,
      HasAbelianCohomologicalDimensionLE.mono isInfinityTopos_spaces
        (hasAbelianCohomologicalDimensionLE_of_hasStrongCohomologicalDimLE
          isInfinityTopos_spaces isFinal_ptObj hstrong)
        (WithBot.coe_le_coe.2 (Nat.zero_le 1))⟩

/-! ### 3. Satisfiability witness for `GerbeObstructionClasses` and `n = 0, 1, 2` equivalences -/

/-- Satisfiability witness: `spaces.{0}` satisfies `GerbeObstructionClasses spaces.{0} ptObj`
(every `k`-gerbe in `spaces.{0}` has a global section, witnessed by the trivial `(k + 1)`-EM object
`Edge.id ptObj`). -/
private theorem gerbeObstructionClasses_spaces :
    GerbeObstructionClasses spaces.{0} ptObj := by
  have hstrong : LowDegreeNonabelianCohomologyDim.HasStrongCohomologicalDimLE spaces.{0} ptObj 0 :=
    LowDegreeNonabelianCohomologyDim.hasStrongCohomologicalDimLE_of_hasHomotopyDimensionLE
      isFinal_ptObj (hasHomotopyDimensionLE_zero_spaces isFinal_ptObj)
  intro k _ x hx
  obtain ⟨s⟩ := hstrong k (Nat.zero_le k) x hx
  let p := arrowVertexOfEdge (Edge.id ptObj)
  have hpEM : IsEilenbergMacLaneObject (k + 1) p :=
    (isEilenbergMacLaneObject_arrowVertexOfEdge_iff_isGerbe (Edge.id ptObj)).2
      ⟨isFinal_ptObj, isGerbe_of_isFinal isFinal_ptObj (k + 1)⟩
  have h0 : (arrowEndpoint spaces.{0} 0).app (op ⦋0⦌) p = ptObj :=
    LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_zero (Edge.id ptObj)
  have h1 : (arrowEndpoint spaces.{0} 1).app (op ⦋0⦌) p = ptObj :=
    LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_one (Edge.id ptObj)
  refine ⟨p, eqToHom (congrArg HomotopyCategory.mk h1.symm), hpEM, ?_⟩
  constructor
  · intro _
    exact ⟨eqToHom (congrArg HomotopyCategory.mk h0.symm),
      (isTerminalOfIsFinal (h1.symm ▸ isFinal_ptObj)).hom_ext _ _⟩
  · intro _
    exact ⟨homMk s⟩

example :
    (LowDegreeNonabelianCohomologyDim.HasStrongCohomologicalDimLE spaces.{0} ptObj 2 ↔
        HasAbelianCohomologicalDimensionLE spaces.{0} isInfinityTopos_spaces ptObj ((2 : ℕ) : WithBot ℕ)) ∧
      (LowDegreeNonabelianCohomologyDim.HasStrongCohomologicalDimLE spaces.{0} ptObj 1 ↔
        (∀ x : spaces.{0} _⦋0⦌, IsGerbe 1 x → Nonempty (Edge ptObj x)) ∧
        HasAbelianCohomologicalDimensionLE spaces.{0} isInfinityTopos_spaces ptObj ((1 : ℕ) : WithBot ℕ)) ∧
      (LowDegreeNonabelianCohomologyDim.HasStrongCohomologicalDimLE spaces.{0} ptObj 0 ↔
        (∀ x : spaces.{0} _⦋0⦌, IsGerbe 0 x → Nonempty (Edge ptObj x)) ∧
        (∀ x : spaces.{0} _⦋0⦌, IsGerbe 1 x → Nonempty (Edge ptObj x)) ∧
        HasAbelianCohomologicalDimensionLE spaces.{0} isInfinityTopos_spaces ptObj ((0 : ℕ) : WithBot ℕ)) ∧
      (HasHomotopyDimensionLE spaces.{0} ptObj 2 ↔
        HasAbelianCohomologicalDimensionLE spaces.{0} isInfinityTopos_spaces ptObj ((2 : ℕ) : WithBot ℕ)) :=
  ⟨hasStrongCohomologicalDimLE_iff_hasAbelianCohomologicalDimensionLE_of_two_le
      isInfinityTopos_spaces isFinal_ptObj (le_refl 2) gerbeObstructionClasses_spaces,
    hasStrongCohomologicalDimLE_one_iff_of_gerbeObstructionClasses
      isInfinityTopos_spaces isFinal_ptObj gerbeObstructionClasses_spaces,
    hasStrongCohomologicalDimLE_zero_iff_of_gerbeObstructionClasses
      isInfinityTopos_spaces isFinal_ptObj gerbeObstructionClasses_spaces,
    hasHomotopyDimensionLE_iff_hasAbelianCohomologicalDimensionLE_of_two_le_of_gerbeObstructionClasses
      isInfinityTopos_spaces isFinal_ptObj ⟨0, hasHomotopyDimensionLE_zero_spaces isFinal_ptObj⟩
      (le_refl 2) gerbeObstructionClasses_spaces⟩

/-! ### 4. Concrete low-degree (`n = 0`) `B A₅` abelian-vs-nonabelian separation -/

/-- In `spaces.{0}`: `B A₅` is a `1`-gerbe whose constant-coefficient abelian `H¹(B A₅; ℤ/2)`
vanishes while nonabelian `H¹(B A₅; A₅)` has two distinct classes. -/
example :
    IsGerbe 1 (classifyingSpace (alternatingGroup (Fin 5))) ∧
      Subsingleton (cohomologySet (classifyingSpace (alternatingGroup (Fin 5)))
        (classifyingSpace (Multiplicative (ZMod 2)))) ∧
      ∃ x y : cohomologySet (classifyingSpace (alternatingGroup (Fin 5)))
        (classifyingSpace (alternatingGroup (Fin 5))), x ≠ y := by
  refine ⟨isGerbe_one_classifyingSpace (alternatingGroup (Fin 5)),
    subsingleton_cohomologySet_classifyingSpace_alternatingFive_of_commGroup
      (Multiplicative (ZMod 2)), ?_⟩
  by_contra h
  push Not at h
  exact not_subsingleton_cohomologySet_classifyingSpace_alternatingFive_self ⟨h⟩

/-- In the genuine slice `∞`-topos `spaces_{/B A₅}`:
- constant abelian `H¹(spaces_{/B A₅}; π^*(B(ℤ/2)))` vanishes,
- constant nonabelian `H¹(spaces_{/B A₅}; π^*(B A₅))` is nontrivial,
- and `spaces_{/B A₅}` fails `HasStrongCohomologicalDimLE _ t 0`, `HasPointedEMVanishingLE _ t 0`,
  and `ToposCohomologyGroups.HasStrongCohomologicalDimLE _ t 0`. -/
example :
    IsEilenbergMacLaneObject 1 (arrowVertexOfEdge
        (constClassifyingEMOneEdge (alternatingGroup (Fin 5)) (alternatingGroup (Fin 5)))) ∧
      Subsingleton (emCohomologySet
        (overcategoryVertex (Edge.id (classifyingSpace (alternatingGroup (Fin 5)))))
        (arrowVertexOfEdge
          (constClassifyingEMOneEdge (alternatingGroup (Fin 5)) (Multiplicative (ZMod 2))))) ∧
      ¬ Subsingleton (emCohomologySet
        (overcategoryVertex (Edge.id (classifyingSpace (alternatingGroup (Fin 5)))))
        (arrowVertexOfEdge
          (constClassifyingEMOneEdge (alternatingGroup (Fin 5)) (alternatingGroup (Fin 5))))) ∧
      ¬ LowDegreeNonabelianCohomologyDim.HasStrongCohomologicalDimLE
        (simplicialOvercategory (SSet.const (classifyingSpace (alternatingGroup (Fin 5))) :
          (Δ[0] : SSet.{1}) ⟶ spaces.{0}))
        (overcategoryVertex (Edge.id (classifyingSpace (alternatingGroup (Fin 5))))) 0 ∧
      ¬ LowDegreeNonabelianCohomologyDim.HasPointedEMVanishingLE
        (simplicialOvercategory (SSet.const (classifyingSpace (alternatingGroup (Fin 5))) :
          (Δ[0] : SSet.{1}) ⟶ spaces.{0}))
        (overcategoryVertex (Edge.id (classifyingSpace (alternatingGroup (Fin 5))))) 0 ∧
      ¬ ToposCohomologyGroups.HasStrongCohomologicalDimLE
        (simplicialOvercategory (SSet.const (classifyingSpace (alternatingGroup (Fin 5))) :
          (Δ[0] : SSet.{1}) ⟶ spaces.{0}))
        (overcategoryVertex (Edge.id (classifyingSpace (alternatingGroup (Fin 5)))))
        ((0 : ℕ) : WithBot ℕ) :=
  ⟨isEilenbergMacLaneObject_one_constClassifyingEMOne _ _,
    subsingleton_slice_alternatingFive_constClassifyingEMOne_of_commGroup (Multiplicative (ZMod 2)),
    not_subsingleton_slice_alternatingFive_constClassifyingEMOne_self,
    not_hasStrongCohomologicalDimLE_zero_slice_alternatingFive,
    not_hasPointedEMVanishingLE_zero_slice_alternatingFive,
    not_toposStrongCohomologicalDimLE_zero_slice_alternatingFive⟩

/-! ### 5. Non-spaces `∞`-topos witness: `Shv(Spec ℚ⟦X⟧)` at `n = 0` -/

example :
    let X : SSet.{1} := sheavesOfSpace (ULift.{1} (PrimeSpectrum ℚ⟦X⟧)) spaces.{0}
    let hX : IsInfinityTopos.{0, 1} X :=
      isInfinityTopos_sheavesOfSpace (ULift.{1} (PrimeSpectrum ℚ⟦X⟧))
    letI : HasFiniteProducts (discreteObjectsCategory X) :=
      hX.connectivityAmbient.hasFiniteProducts_discreteObjectsCategory
    letI : CartesianMonoidalCategory (discreteObjectsCategory X) :=
      CartesianMonoidalCategory.ofHasFiniteProducts
    letI : BraidedCategory (discreteObjectsCategory X) :=
      BraidedCategory.ofCartesianMonoidalCategory
    ∃ t : X _⦋0⦌, IsFinal X t ∧
      LowDegreeNonabelianCohomologyDim.HasStrongCohomologicalDimLE X t 0 ∧
      HasAbelianCohomologicalDimensionLE X hX t ((0 : ℕ) : WithBot ℕ) ∧
      ∀ G : Grp (discreteObjectsCategory X),
        Subsingleton ((nonabelianCohomologyOneFunctor hX t).obj G) := by
  let X : SSet.{1} := sheavesOfSpace (ULift.{1} (PrimeSpectrum ℚ⟦X⟧)) spaces.{0}
  let hX : IsInfinityTopos.{0, 1} X :=
    isInfinityTopos_sheavesOfSpace (ULift.{1} (PrimeSpectrum ℚ⟦X⟧))
  let : X.Quasicategory := hX.connectivityAmbient.quasicategory
  let : HasFiniteProducts (discreteObjectsCategory X) :=
    hX.connectivityAmbient.hasFiniteProducts_discreteObjectsCategory
  let : CartesianMonoidalCategory (discreteObjectsCategory X) :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  let : BraidedCategory (discreteObjectsCategory X) :=
    BraidedCategory.ofCartesianMonoidalCategory
  obtain ⟨-, ⟨t, ht⟩, h, -⟩ :=
    homotopyDimension_and_heytingDim_primeSpectrum_of_isDiscreteValuationRing ℚ⟦X⟧
  have hstrong : LowDegreeNonabelianCohomologyDim.HasStrongCohomologicalDimLE X t 0 :=
    LowDegreeNonabelianCohomologyDim.hasStrongCohomologicalDimLE_of_hasHomotopyDimensionLE ht
      (h t ht).1
  exact ⟨t, ht, hstrong,
    hasAbelianCohomologicalDimensionLE_of_hasStrongCohomologicalDimLE hX ht hstrong,
    subsingleton_nonabelianCohomologyOne_of_hasStrongCohomologicalDimLE_zero hX ht hstrong⟩

end

end HigherToposTheory.Examples.StrongCohomologicalDimBridge
