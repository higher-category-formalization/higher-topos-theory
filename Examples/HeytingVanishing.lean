module

import HigherToposTheory.Chapter1.KanComplexes
import HigherToposTheory.Chapter1.WeakContractibility
import HigherToposTheory.Chapter2.HomotopyCartesianSquares
import HigherToposTheory.Chapter7.HeytingVanishing

/-!
# Examples and Negative Controls for HTT §7.2.4 (`7.2.4.8`–`7.2.4.17`)

Exercises the public API of `HigherToposTheory.Chapter7.HeytingVanishing` on concrete positive
witnesses and negative controls:

- **Positive witnesses**:
  1. **Constant point sheaf on `SierpinskiTwo`** (`HeytingDim = 1`): `IsHeytingKanSheaf`, locally
     and strongly `k`-connective for every `k : ℤ`, exercising HTT Theorem `7.2.4.14`
     (`SatisfiesGlobalVanishingRel` and `SatisfiesGlobalVanishingAbs`), Corollary `7.2.4.15`
     (spectral pushforward along `SierpinskiTwo → PUnit`), Corollary `7.2.4.16` (`k`-connectivity
     of global sections), and Corollary `7.2.4.17` (surjectivity on `π₀` and nonemptiness of
     global sections).
  2. **Locally `0`-connective sheaf on `PUnit`** (`HeytingDim = 0`): `constantSheafOnSingleton ∂Δ[1]`
     is locally `0`-connective, hence strongly `0`-connective by Remark `7.2.4.11` and satisfies
     Corollary `7.2.4.17` (`π₀`-surjectivity and nonempty global sections).
- **Negative controls**:
  1. **Sharpness of HTT Lemma `7.2.4.12` (Hub erratum `#3013`)**: on `X = PUnit`, with
     `F = constantSheafOnSingleton ∂Δ[1]` (`IsStronglyConnectiveIn ⊤ F 0`) and
     `i = (boundary 1).ι : ∂Δ[1] ⟶ Δ[1]` (`m = 1`), the printed dimension bound `< m - 1 - k = 0`
     fails (forcing `K = ∅` and a nonexistent retraction `Δ[1] ⟶ ∂Δ[1]`), whereas the sharp bound
     `< m - k = 1` from `IsStronglyConnectiveIn.extend_mono_finite` holds.
  2. **Ambient-space dependence of strong `k`-connectivity (HTT Remark `7.2.4.9`)**:
     `sierpinskiTwo_strongConnectivity_depends_on_ambient`.
  3. **Sharpness of the global connectivity bound in Corollary `7.2.4.16`**: on `PUnit`,
     `constantSheafOnSingleton ∂Δ[1]` is strongly `0`-connective so its global sections are
     `0`-connective, yet NOT `1`-connective.
-/

open CategoryTheory Opposite SSet TopologicalSpace Topology HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.HeytingVanishing

noncomputable section

/-! ### Helper: `Δ[0]` is a weakly contractible Kan complex, and `∂Δ[1]` is not `1`-connective -/

private theorem no_retraction_boundaryOne :
    ¬ ∃ η : (Δ[1] : SSet.{0}) ⟶ (∂Δ[1] : SSet.{0}), (boundary 1).ι ≫ η = 𝟙 (∂Δ[1] : SSet.{0}) := by
  rintro ⟨η, hRetr⟩
  let s : (∂Δ[1] : SSet.{0}) _⦋1⦌ := η.app (op ⦋1⦌) (stdSimplex.objMk .id)
  have hNotSurj : ¬ Function.Surjective (stdSimplex.asOrderHom s.1) := s.2
  have hv0 : stdSimplex.asOrderHom s.1 0 = 0 := by
    let x0 : (∂Δ[1] : SSet.{0}) _⦋0⦌ :=
      ⟨stdSimplex.obj₀Equiv.symm (0 : Fin 2), by simp [boundary_obj_eq_univ 0 1 (by omega)]⟩
    have h1 : η.app (op ⦋0⦌) ((boundary 1).ι.app (op ⦋0⦌) x0) = x0 :=
      congrArg (fun φ : (∂Δ[1] : SSet.{0}) ⟶ (∂Δ[1] : SSet.{0}) ↦ φ.app (op ⦋0⦌) x0) hRetr
    have h2 := NatTrans.naturality_apply η (SimplexCategory.δ (1 : Fin 2)).op
      (stdSimplex.objMk .id)
    have h3 : (Δ[1] : SSet.{0}).map (SimplexCategory.δ (1 : Fin 2)).op (stdSimplex.objMk .id) =
        (boundary 1).ι.app (op ⦋0⦌) x0 := by
      apply stdSimplex.objEquiv.injective; ext i; fin_cases i; rfl
    have h4 : (∂Δ[1] : SSet.{0}).map (SimplexCategory.δ (1 : Fin 2)).op s = x0 := by
      dsimp only [s]; rw [← h2, h3, h1]
    exact congrArg (fun t : (∂Δ[1] : SSet.{0}) _⦋0⦌ ↦ stdSimplex.asOrderHom t.1 0) h4
  have hv1 : stdSimplex.asOrderHom s.1 1 = 1 := by
    let x1 : (∂Δ[1] : SSet.{0}) _⦋0⦌ :=
      ⟨stdSimplex.obj₀Equiv.symm (1 : Fin 2), by simp [boundary_obj_eq_univ 0 1 (by omega)]⟩
    have h1 : η.app (op ⦋0⦌) ((boundary 1).ι.app (op ⦋0⦌) x1) = x1 :=
      congrArg (fun φ : (∂Δ[1] : SSet.{0}) ⟶ (∂Δ[1] : SSet.{0}) ↦ φ.app (op ⦋0⦌) x1) hRetr
    have h2 := NatTrans.naturality_apply η (SimplexCategory.δ (0 : Fin 2)).op
      (stdSimplex.objMk .id)
    have h3 : (Δ[1] : SSet.{0}).map (SimplexCategory.δ (0 : Fin 2)).op (stdSimplex.objMk .id) =
        (boundary 1).ι.app (op ⦋0⦌) x1 := by
      apply stdSimplex.objEquiv.injective; ext i; fin_cases i; rfl
    have h4 : (∂Δ[1] : SSet.{0}).map (SimplexCategory.δ (0 : Fin 2)).op s = x1 := by
      dsimp only [s]; rw [← h2, h3, h1]
    exact congrArg (fun t : (∂Δ[1] : SSet.{0}) _⦋0⦌ ↦ stdSimplex.asOrderHom t.1 0) h4
  apply hNotSurj
  intro b
  fin_cases b
  · exact ⟨0, hv0⟩
  · exact ⟨1, hv1⟩

private def constPointSheaf (X : Type) [TopologicalSpace X] : (Opens X)ᵒᵖ ⥤ SSet.{0} where
  obj _ := (Δ[0] : SSet.{0})
  map _ := 𝟙 (Δ[0] : SSet.{0})

private def isInitialBoundaryZero : Limits.IsInitial (∂Δ[0] : SSet.{0}) :=
  Limits.IsInitial.ofIso Subcomplex.isInitialBot (Subcomplex.eqToIso boundary_zero.symm)

private theorem constPointSheaf_isHeytingKanSheaf (X : Type) [TopologicalSpace X] :
    IsHeytingKanSheaf (constPointSheaf X) where
  kan _ := kanComplex_standardPoint
  empty_contractible := by
    have : (Δ[0] : SSet.{0}).KanComplex := kanComplex_standardPoint
    refine (isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map (Δ[0] : SSet.{0})).2 ?_
    have hEq : stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{0}) = 𝟙 (Δ[0] : SSet.{0}) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hEq, CategoryTheory.Functor.map_id]
    infer_instance
  mayerVietoris U W _ _ := by
    have : (Δ[0] : SSet.{0}).KanComplex := kanComplex_standardPoint
    have hComm : CommSq (𝟙 (Δ[0] : SSet.{0})) (𝟙 (Δ[0] : SSet.{0}))
        (𝟙 (Δ[0] : SSet.{0})) (𝟙 (Δ[0] : SSet.{0})) := ⟨rfl⟩
    let R : KanFibrationReplacement (𝟙 (Δ[0] : SSet.{0})) :=
      { obj := (Δ[0] : SSet.{0})
        i := 𝟙 (Δ[0] : SSet.{0})
        p := 𝟙 (Δ[0] : SSet.{0})
        fac := Category.id_comp _
        hasSimplicialHomotopyInverse := hasSimplicialHomotopyInverse_of_isIso (𝟙 _)
        fibration := inferInstance }
    refine (isHomotopyCartesian_iff_exists hComm).2 ⟨R, ?_⟩
    have hIso : IsIso (R.gap hComm) :=
      ⟨⟨stdSimplex.isTerminalObj₀.from _,
        stdSimplex.isTerminalObj₀.hom_ext _ _,
        by apply Limits.pullback.hom_ext <;> exact stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
    exact hasSimplicialHomotopyInverse_of_isIso (R.gap hComm)

private theorem constPointSheaf_isLocallyKanConnective (X : Type) [TopologicalSpace X] (k : ℤ) :
    IsLocallyKanConnective (constPointSheaf X) k := by
  intro U _ m _ ζ
  refine ⟨PUnit.{1}, fun _ ↦ U, fun _ ↦ le_rfl, Set.iUnion_const _, fun _ ↦ ?_⟩
  exact ⟨stdSimplex.isTerminalObj₀.from Δ[m], stdSimplex.isTerminalObj₀.hom_ext _ _⟩

private theorem constPointSheaf_isStronglyConnective (X : Type) [TopologicalSpace X] (k : ℤ) :
    IsStronglyConnective (constPointSheaf X) k := by
  intro U hUc m ζ
  have hEmpty : IsEmpty (closure (∅ : Set X) : Set X) := by simp
  refine ⟨∅, isCocompactClosedIn_empty U.isOpen hUc, hasHeytingDimLTInt_of_isEmpty _ _,
    PUnit.{1}, fun _ ↦ U, fun _ ↦ le_rfl,
    (Set.iUnion_const (U : Set X)).trans (Set.sdiff_empty (s := (U : Set X))).symm, fun _ ↦ ?_⟩
  exact ⟨stdSimplex.isTerminalObj₀.from Δ[m], stdSimplex.isTerminalObj₀.hom_ext _ _⟩

/-! ### Positive witness 1: `constPointSheaf SierpinskiTwo` (`7.2.4.14`–`7.2.4.17`) -/

private theorem sierpinskiTwo_isHeyting : IsHeytingSpace SierpinskiTwo.{0} :=
  SierpinskiTwo.isHeytingSpace

private theorem sierpinskiTwo_dimLE_one :
    HasHeytingDimLE SierpinskiTwo.{0} ((1 : ℕ) : Ordinal.{0}) := by
  simpa using SierpinskiTwo.sierpinskiTwo_heytingDim_counterexample.{0}.2.1

private theorem punit_isHeyting : IsHeytingSpace PUnit.{1} :=
  IsHeytingSpace.of_noetherianSpace PUnit.{1}

private theorem punit_dimLE_zero :
    HasHeytingDimLE PUnit.{1} ((0 : ℕ) : Ordinal.{0}) := by
  have : IsHeytingSpace PUnit.{1} := punit_isHeyting
  simpa using (hasHeytingDimLE_zero_iff_t2Space PUnit.{1}).2 inferInstance

/-- Positive witness for HTT Theorem `7.2.4.14`: `constPointSheaf SierpinskiTwo` satisfies both
global vanishing conditions `(1)` and `(2)` for every integer `k`. -/
example (k : ℤ) :
    SatisfiesGlobalVanishingRel (constPointSheaf SierpinskiTwo.{0}) k ∧
      SatisfiesGlobalVanishingAbs (constPointSheaf SierpinskiTwo.{0}) k := by
  have : IsHeytingSpace SierpinskiTwo.{0} := sierpinskiTwo_isHeyting
  have hTfae := isStronglyConnective_tfae sierpinskiTwo_dimLE_one
    (constPointSheaf_isHeytingKanSheaf SierpinskiTwo.{0}) k
  have hStrong := constPointSheaf_isStronglyConnective SierpinskiTwo.{0} k
  exact ⟨(hTfae.out 3 1).mp hStrong, (hTfae.out 3 2).mp hStrong⟩

/-- Positive witness for HTT Corollary `7.2.4.15`: spectral pushforward along
`π : SierpinskiTwo → PUnit` carries strongly `k`-connective sheaves to strongly `k`-connective
sheaves. -/
example (k : ℤ) :
    IsStronglyConnective
      (pushforwardSheaf (continuous_const : Continuous (fun _ : SierpinskiTwo.{0} ↦ PUnit.unit))
        (constPointSheaf SierpinskiTwo.{0})) k := by
  have : IsHeytingSpace SierpinskiTwo.{0} := sierpinskiTwo_isHeyting
  have : IsHeytingSpace PUnit.{1} := punit_isHeyting
  have hSpec : IsSpectralMap (fun _ : SierpinskiTwo.{0} ↦ PUnit.unit) :=
    ⟨continuous_const, fun s _ _ ↦ (Set.toFinite _).isCompact⟩
  refine pushforwardSheaf_isStronglyConnective sierpinskiTwo_dimLE_one punit_dimLE_zero
    (fun _ : SierpinskiTwo.{0} ↦ PUnit.unit) hSpec ?_
    (constPointSheaf_isHeytingKanSheaf SierpinskiTwo.{0})
    (constPointSheaf_isStronglyConnective SierpinskiTwo.{0} k)
  intro r K _ _
  refine ⟨Set.univ, isCocompactClosed_univ PUnit.{1}, Set.subset_univ _, ?_⟩
  have hDim0 : HasHeytingDimLE (Set.univ : Set PUnit.{1}) ((0 : Ordinal.{0}) : WithBot Ordinal.{0}) :=
    punit_dimLE_zero.of_homeomorph (Homeomorph.Set.univ PUnit.{1}).symm
  exact hDim0.mono (WithBot.coe_le_coe.mpr (zero_le : (0 : Ordinal.{0}) ≤ (r : Ordinal.{0})))

/-- Positive witness for HTT Corollary `7.2.4.16`: global sections of `constPointSheaf SierpinskiTwo`
are `k`-connective for every `k : ℤ`. -/
example (k : ℤ) :
    IsKanConnective ((constPointSheaf SierpinskiTwo.{0}).obj (op ⊤)) k := by
  have : IsHeytingSpace SierpinskiTwo.{0} := sierpinskiTwo_isHeyting
  exact isKanConnective_globalSections sierpinskiTwo_dimLE_one
    (constPointSheaf_isHeytingKanSheaf SierpinskiTwo.{0})
    (constPointSheaf_isStronglyConnective SierpinskiTwo.{0} k)

/-- Positive witness for HTT Corollary `7.2.4.17`: `constPointSheaf SierpinskiTwo` has surjective
`π₀(F(⊤)) → π₀(F(U))` on every compact open `U` and nonempty global sections. -/
example (U : Opens SierpinskiTwo.{0}) (hUc : IsCompact (U : Set SierpinskiTwo.{0})) :
    Function.Surjective (SSet.mapπ₀
      ((constPointSheaf SierpinskiTwo.{0}).map (homOfLE le_top : U ⟶ ⊤).op)) ∧
      Nonempty ((constPointSheaf SierpinskiTwo.{0}).obj (op ⊤) _⦋0⦌) := by
  have : IsHeytingSpace SierpinskiTwo.{0} := sierpinskiTwo_isHeyting
  have hConn := constPointSheaf_isLocallyKanConnective SierpinskiTwo.{0} 1
  exact ⟨mapπ₀_globalSections_surjective_of_locallyConnective sierpinskiTwo_dimLE_one
      (constPointSheaf_isHeytingKanSheaf SierpinskiTwo.{0}) hConn U hUc,
    nonempty_globalSections_of_locallyConnective sierpinskiTwo_dimLE_one
      (constPointSheaf_isHeytingKanSheaf SierpinskiTwo.{0}) hConn⟩

/-! ### Positive witness 2: `constantSheafOnSingleton ∂Δ[1]` on `PUnit` (`7.2.4.11`) and `fiberSheaf` (`7.2.4.13`) -/

/-- Positive witness for HTT Remark `7.2.4.11`: on `PUnit` (`HeytingDim ≤ 0`),
`constantSheafOnSingleton ∂Δ[1]` is locally `0`-connective, hence strongly `0`-connective. -/
example :
    letI : IsHeytingSpace PUnit.{1} := punit_isHeyting
    IsStronglyConnective (constantSheafOnSingleton (∂Δ[1] : SSet.{0}) : (Opens PUnit.{1})ᵒᵖ ⥤ SSet.{0}) 0 := by
  let : IsHeytingSpace PUnit.{1} := punit_isHeyting
  let F : (Opens PUnit.{1})ᵒᵖ ⥤ SSet.{0} := constantSheafOnSingleton (∂Δ[1] : SSet.{0})
  have hLoc : IsLocallyKanConnective F 0 := by
    intro U _ m hm _
    have hm0 : m = 0 := by omega
    subst hm0
    refine ⟨PUnit.{1}, fun _ ↦ U, fun _ ↦ le_rfl, Set.iUnion_const _, fun _ ↦ ?_⟩
    by_cases hU : U = ⊥
    · refine ⟨stdSimplex.isTerminalObj₀.from Δ[0] ≫
          eqToHom (by simp [F, constantSheafOnSingleton, hU]), isInitialBoundaryZero.hom_ext _ _⟩
    · let pt : (Δ[0] : SSet.{0}) ⟶ (∂Δ[1] : SSet.{0}) :=
        SSet.yonedaEquiv.symm ⟨stdSimplex.obj₀Equiv.symm (0 : Fin 2), by
          simp [boundary_obj_eq_univ 0 1 (by omega)]⟩
      refine ⟨pt ≫ eqToHom (by simp [F, constantSheafOnSingleton, hU]),
        isInitialBoundaryZero.hom_ext _ _⟩
  simpa only [Nat.cast_zero, sub_zero] using hLoc.isStronglyConnective_sub punit_dimLE_zero

/-- Positive witness for HTT Lemma `7.2.4.13`: the relative fiber sheaf of `constPointSheaf` on
`⊤ : CompactOpens SierpinskiTwo` is a Heyting Kan sheaf and strongly `(k - m)`-connective. -/
example (k : ℤ) (m : ℕ) :
    letI : IsHeytingSpace SierpinskiTwo.{0} := sierpinskiTwo_isHeyting
    let V : CompactOpens SierpinskiTwo.{0} := ⊤
    let F : (Opens V)ᵒᵖ ⥤ SSet.{0} := constPointSheaf V
    let η : (∂Δ[m] : SSet.{0}) ⟶ F.obj (op ⊤) := stdSimplex.isTerminalObj₀.from _
    IsHeytingKanSheaf (fiberSheaf F η) ∧ IsStronglyConnectiveIn V (fiberSheaf F η) (k - m) := by
  let : IsHeytingSpace SierpinskiTwo.{0} := sierpinskiTwo_isHeyting
  let V : CompactOpens SierpinskiTwo.{0} := ⊤
  let F : (Opens V)ᵒᵖ ⥤ SSet.{0} := constPointSheaf V
  let η : (∂Δ[m] : SSet.{0}) ⟶ F.obj (op ⊤) := stdSimplex.isTerminalObj₀.from _
  have hF : IsHeytingKanSheaf F := constPointSheaf_isHeytingKanSheaf V
  have hStrong : IsStronglyConnectiveIn V F k := by
    intro U hUc r _
    have hEmpty : IsEmpty (closure ((↑) '' (∅ : Set V) : Set SierpinskiTwo.{0}) : Set SierpinskiTwo.{0}) := by
      simp
    refine ⟨∅, isCocompactClosedIn_empty U.isOpen hUc, hasHeytingDimLTInt_of_isEmpty _ _,
      PUnit.{1}, fun _ ↦ U, fun _ ↦ le_rfl,
      (Set.iUnion_const (U : Set V)).trans (Set.sdiff_empty (s := (U : Set V))).symm, fun _ ↦ ?_⟩
    exact ⟨stdSimplex.isTerminalObj₀.from Δ[r], stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact ⟨fiberSheaf_isHeytingKanSheaf hF η, hStrong.fiberSheaf_sub η⟩

/-! ### Negative control 1 (HTT Lemma `7.2.4.12` / Hub erratum `#3013`): printed bound `< m - 1 - k` fails -/

/-- Negative control for Hub erratum `#3013`:
On `X = PUnit.{1}` (`HeytingDim = 0`), the sheaf `F = constantSheafOnSingleton ∂Δ[1]` is strongly
`0`-connective on `V = ⊤ : CompactOpens PUnit.{1}`. For the finite monomorphism
`i = (boundary 1).ι : ∂Δ[1] ⟶ Δ[1]` of dimension `m = 1`:
1. The sharp bound `< m - k = 1` from `IsStronglyConnectiveIn.extend_mono_finite` holds.
2. The printed bound `< m - 1 - k = 0` from HTT Lemma `7.2.4.12` (April 9, 2017 PDF p. 763 /
   printed p. 745) fails: no cocompact closed `K ⊆ ⊤` with `HasHeytingDimLTInt (closure K) 0`
   admits a local extension of `id : ∂Δ[1] ⟶ F(⊤)` across `(boundary 1).ι`. -/
theorem lemma_7_2_4_12_printed_bound_counterexample :
    letI : IsHeytingSpace PUnit.{1} := punit_isHeyting
    let V : CompactOpens PUnit.{1} := ⊤
    let F : (Opens V)ᵒᵖ ⥤ SSet.{0} := constantSheafOnSingleton (∂Δ[1] : SSet.{0})
    have hTopNeBot : (⊤ : Opens V) ≠ ⊥ := fun h ↦ by
      have : (⟨PUnit.unit, trivial⟩ : V) ∈ (⊥ : Opens V) := by rw [← h]; trivial
      exact this
    let ζ : (∂Δ[1] : SSet.{0}) ⟶ F.obj (op ⊤) :=
      eqToHom (by simp [F, constantSheafOnSingleton, hTopNeBot])
    IsStronglyConnectiveIn V F 0 ∧
      (∃ (K : Set V), IsCocompactClosedIn ((⊤ : Opens V) : Set V) K ∧
        HasHeytingDimLTInt (closure ((↑) '' K : Set PUnit.{1}) : Set PUnit.{1}) ((1 : ℕ) - (0 : ℤ)) ∧
        ∃ (ι : Type) (Uα : ι → Opens V) (hLe : ∀ α, Uα α ≤ ⊤),
          (⋃ α, (Uα α : Set V)) = ((⊤ : Opens V) : Set V) \ K ∧
          ∀ α, ∃ η : (Δ[1] : SSet.{0}) ⟶ F.obj (op (Uα α)),
            (boundary 1).ι ≫ η = ζ ≫ F.map (homOfLE (hLe α)).op) ∧
      ¬ (∃ (K : Set V), IsCocompactClosedIn ((⊤ : Opens V) : Set V) K ∧
        HasHeytingDimLTInt (closure ((↑) '' K : Set PUnit.{1}) : Set PUnit.{1})
          (((1 : ℕ) : ℤ) - 1 - 0) ∧
        ∃ (ι : Type) (Uα : ι → Opens V) (hLe : ∀ α, Uα α ≤ ⊤),
          (⋃ α, (Uα α : Set V)) = ((⊤ : Opens V) : Set V) \ K ∧
          ∀ α, ∃ η : (Δ[1] : SSet.{0}) ⟶ F.obj (op (Uα α)),
            (boundary 1).ι ≫ η = ζ ≫ F.map (homOfLE (hLe α)).op) := by
  let : IsHeytingSpace PUnit.{1} := punit_isHeyting
  let V : CompactOpens PUnit.{1} := ⊤
  let F : (Opens V)ᵒᵖ ⥤ SSet.{0} := constantSheafOnSingleton (∂Δ[1] : SSet.{0})
  have hTopNeBot : (⊤ : Opens V) ≠ ⊥ := fun h ↦ by
    have : (⟨PUnit.unit, trivial⟩ : V) ∈ (⊥ : Opens V) := by rw [← h]; trivial
    exact this
  let ζ : (∂Δ[1] : SSet.{0}) ⟶ F.obj (op ⊤) :=
    eqToHom (by simp [F, constantSheafOnSingleton, hTopNeBot])
  have hF0 : IsLocallyKanConnective F 0 := by
    intro U _ m hm _
    have hm0 : m = 0 := by omega
    subst hm0
    refine ⟨PUnit.{1}, fun _ ↦ U, fun _ ↦ le_rfl, Set.iUnion_const _, fun _ ↦ ?_⟩
    by_cases hU : U = ⊥
    · refine ⟨stdSimplex.isTerminalObj₀.from Δ[0] ≫
          eqToHom (by simp [F, constantSheafOnSingleton, hU]), isInitialBoundaryZero.hom_ext _ _⟩
    · let pt : (Δ[0] : SSet.{0}) ⟶ (∂Δ[1] : SSet.{0}) :=
        SSet.yonedaEquiv.symm ⟨stdSimplex.obj₀Equiv.symm (0 : Fin 2), by
          simp [boundary_obj_eq_univ 0 1 (by omega)]⟩
      refine ⟨pt ≫ eqToHom (by simp [F, constantSheafOnSingleton, hU]),
        isInitialBoundaryZero.hom_ext _ _⟩
  have hStrong : IsStronglyConnectiveIn V F 0 := by
    simpa only [Nat.cast_zero, sub_zero] using hF0.isStronglyConnectiveIn_sub punit_dimLE_zero
  have hSharp : ∃ (K : Set V), IsCocompactClosedIn ((⊤ : Opens V) : Set V) K ∧
      HasHeytingDimLTInt (closure ((↑) '' K : Set PUnit.{1}) : Set PUnit.{1}) ((1 : ℕ) - (0 : ℤ)) ∧
      ∃ (ι : Type) (Uα : ι → Opens V) (hLe : ∀ α, Uα α ≤ ⊤),
        (⋃ α, (Uα α : Set V)) = ((⊤ : Opens V) : Set V) \ K ∧
        ∀ α, ∃ η : (Δ[1] : SSet.{0}) ⟶ F.obj (op (Uα α)),
          (boundary 1).ι ≫ η = ζ ≫ F.map (homOfLE (hLe α)).op :=
    hStrong.extend_mono_finite (boundary 1).ι (m := 1) ⊤ isCompact_univ ζ
  refine ⟨hStrong, hSharp, ?_⟩
  rintro ⟨K, _, hDimK, ι, Uα, hLe, hCov, hExt⟩
  have hEmptyCl : IsEmpty (closure ((↑) '' K : Set PUnit.{1}) : Set PUnit.{1}) :=
    (hasHeytingDimLTInt_of_nonpos (by omega : ((1 : ℕ) : ℤ) - 1 - 0 ≤ 0)).1 hDimK
  have hKEmpty : K = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hxK
    exact hEmptyCl.false ⟨x.1, subset_closure ⟨x, hxK, rfl⟩⟩
  rw [hKEmpty, Set.sdiff_empty] at hCov
  have hMem : (⟨PUnit.unit, trivial⟩ : V) ∈ ⋃ α, (Uα α : Set V) := by
    rw [hCov]; trivial
  obtain ⟨α, hα⟩ := Set.mem_iUnion.mp hMem
  have hUαNeBot : Uα α ≠ ⊥ := fun h ↦ by rw [h] at hα; exact hα
  obtain ⟨η, hη⟩ := hExt α
  let η' : (Δ[1] : SSet.{0}) ⟶ (∂Δ[1] : SSet.{0}) :=
    η ≫ eqToHom (by simp [constantSheafOnSingleton, hUαNeBot])
  have hRetr : (boundary 1).ι ≫ η' = 𝟙 (∂Δ[1] : SSet.{0}) := by
    dsimp only [η']
    rw [← Category.assoc, hη]
    dsimp only [ζ, F, constantSheafOnSingleton]
    simp only [hUαNeBot, ↓reduceDIte]
    exact (congrArg (· ≫ _) (eqToHom_trans _ _)).trans ((eqToHom_trans _ _).trans (eqToHom_refl _ _))
  exact no_retraction_boundaryOne ⟨η', hRetr⟩

/-! ### Negative control 2 (HTT Remark `7.2.4.9`): ambient-space dependence -/

example :
    letI : IsHeytingSpace SierpinskiTwo.{0} := SierpinskiTwo.isHeytingSpace
    let V : CompactOpens SierpinskiTwo.{0} :=
      ⟨{SierpinskiTwo.openPt}, SierpinskiTwo.sierpinskiTwo_heytingDim_counterexample.2.2.2.1,
        (Set.finite_singleton _).isCompact⟩
    let F : (Opens V)ᵒᵖ ⥤ SSet.{0} := constantSheafOnSingleton (∂Δ[1] : SSet.{0})
    IsStronglyConnective F 0 ∧ ¬ IsStronglyConnectiveIn V F 0 :=
  sierpinskiTwo_strongConnectivity_depends_on_ambient

/-! ### Negative control 3 (HTT Corollary `7.2.4.16`): global connectivity bound is sharp -/

example :
    let F : (Opens PUnit.{1})ᵒᵖ ⥤ SSet.{0} := constantSheafOnSingleton (∂Δ[1] : SSet.{0})
    IsKanConnective (F.obj (op ⊤)) 0 ∧ ¬ IsKanConnective (F.obj (op ⊤)) 1 := by
  let F : (Opens PUnit.{1})ᵒᵖ ⥤ SSet.{0} := constantSheafOnSingleton (∂Δ[1] : SSet.{0})
  have hTopNeBot : (⊤ : Opens PUnit.{1}) ≠ ⊥ := fun h ↦ by
    have : PUnit.unit ∈ (⊥ : Opens PUnit.{1}) := by rw [← h]; trivial
    exact this
  constructor
  · intro m hm ζ
    have hm0 : m = 0 := by omega
    subst hm0
    let pt : (Δ[0] : SSet.{0}) ⟶ (∂Δ[1] : SSet.{0}) :=
      SSet.yonedaEquiv.symm ⟨stdSimplex.obj₀Equiv.symm (0 : Fin 2), by
        simp [boundary_obj_eq_univ 0 1 (by omega)]⟩
    refine ⟨pt ≫ eqToHom (by simp [constantSheafOnSingleton, hTopNeBot]),
      isInitialBoundaryZero.hom_ext _ _⟩
  · intro h1
    let ζ : (∂Δ[1] : SSet.{0}) ⟶ F.obj (op ⊤) :=
      eqToHom (by simp [F, constantSheafOnSingleton, hTopNeBot])
    obtain ⟨η, hη⟩ := h1 1 le_rfl ζ
    let η' : (Δ[1] : SSet.{0}) ⟶ (∂Δ[1] : SSet.{0}) :=
      η ≫ eqToHom (by simp [constantSheafOnSingleton, hTopNeBot])
    refine no_retraction_boundaryOne ⟨η', ?_⟩
    dsimp only [η']
    rw [← Category.assoc, hη]
    dsimp only [ζ]
    exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)

end

end HigherToposTheory.Examples.HeytingVanishing
