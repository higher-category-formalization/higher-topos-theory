module

import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter5.CompactlyGeneratedTruncation
import HigherToposTheory.Chapter5.PresentablePosets

/-!
# Examples for corrected HTT Corollary 5.5.7.4 and Hub #3300 obstructions

Exercises the actual exported theorems of `HigherToposTheory.Chapter5.CompactlyGeneratedTruncation`
with narrow imports only:

1. **Moving positive witness (`nerve (ULift (Fin 2))` at `n = -2`)**:
   - `C2 := nerve (ULift.{1, 0} (Fin 2))` is `ℵ₀`-compactly generated
     (`IsKappaCompactlyGeneratedQuasicategory.{0, 1} C2 Cardinal.aleph0`).
   - Vertex `1` is `(-2)`-truncated (final in `C2`), whereas vertex `0` is NOT `(-2)`-truncated
     (there is no morphism `1 ⟶ 0` in `Fin 2`), so `τ≤-2 C2 ⊊ C2` and any truncation reflector
     `L : C2 ⟶ τ≤-2 C2` is genuinely moving (`L(0) ≠ 0` in `C2`, collapsing `0 ↦ 1`).
   - Invokes the unconditional combined theorem
     `IsKappaCompactlyGeneratedQuasicategory.exists_truncation_corrected_5_5_7_4` on `C2` at
     `n = -2`, as well as `isTruncatedObject_iff_forall_isKappaCompactObject`,
     `isSmallKappaContinuous_truncatedObjects_ι`, and
     `isKappaCompactlyGeneratedQuasicategory_truncatedObjects`.
2. **Negative controls (Hub `#3300` refutations of printed `ω`-compactness in Clauses (5) and (3))**:
   - **Clause (5)**: invokes `Erratum3300.clause5_atomY_not_retract_of_support_omegaCompact`
     (refuting printed `5.5.7.4(5)` at `{Y}`) and
     `Erratum3300.clause5_exists_omegaCompact_retract_iff` on both `{0, 2}` with `y = false`
     (retract of `τ≤-1` of an `ω`-compact generator) and `{0, 2}` with `y = true` (obstructed).
   - **Clause (3)**: invokes `Erratum3300.clause3_preservesFilteredColimits_fixedPointProbe`
     (`clause3FixedPointProbe` IS ordinary `ω`-compact) alongside
     `Erratum3300.clause3_not_omegaCompact_support_fixedPointProbe` (its support reflection
     `clause3AtomY = {Y}` is NOT compact in `Clause3ClosedSupport`), contrasted with the positive
     compact finite no-`Y` support `clause3FiniteNoYSupport {0, 1}` via
     `Erratum3300.clause3_compact_closedSupport_iff`.
-/

open CategoryTheory Limits Opposite SSet
open scoped Cardinal Simplicial

namespace HigherToposTheory.Examples.CompactlyGeneratedTruncation

noncomputable section

/-! ### 1. Moving positive witness: `(-2)`-truncation of `nerve (ULift (Fin 2))` -/

private abbrev P2 : Type 1 := ULift.{1, 0} (Fin 2)
private abbrev C2 : SSet.{1} := nerve P2

private abbrev v0 : C2 _⦋0⦌ := nerveEquiv.symm (ULift.up (0 : Fin 2))
private abbrev v1 : C2 _⦋0⦌ := nerveEquiv.symm (ULift.up (1 : Fin 2))

private theorem isKappaAccessible_C2 :
    IsKappaAccessibleQuasicategory.{1, 0, 0} C2 Cardinal.aleph0 := by
  have hFin : HasCardinalLT (Fin 2) Cardinal.aleph0.{0} := by
    simp [HasCardinalLT]
  exact isKappaAccessibleQuasicategory_of_smallPoset
    Cardinal.isRegular_aleph0 hFin (categoricalEquivalences.of_isIso (𝟙 C2))

private theorem isPresentable_C2 :
    IsPresentableQuasicategory.{0, 1} C2 :=
  (isPresentableQuasicategory_nerve_ulift_iff_isLUB (A := Fin 2)).2 fun s ↦ ⟨sSup s, isLUB_sSup s⟩

/-- `C2 = nerve (ULift (Fin 2))` is `ℵ₀`-compactly generated. -/
theorem isKappaCompactlyGenerated_C2 :
    IsKappaCompactlyGeneratedQuasicategory.{0, 1} C2 Cardinal.aleph0 :=
  ⟨isPresentable_C2, isKappaAccessible_C2⟩

/-- Vertex `1` is `(-2)`-truncated in `C2` (it is final in `Fin 2`). -/
theorem isTruncated_neg_two_v1 : IsTruncatedObject (-2) v1 := by
  rw [isTruncatedObject_neg_two_iff_isFinal, isFinal_nerve_iff_nonempty_isTerminal]
  exact ⟨IsTerminal.ofUniqueHom (fun x ↦ homOfLE (by
    rcases x with ⟨a⟩; fin_cases a <;> decide)) fun _ _ ↦ Subsingleton.elim _ _⟩

/-- Vertex `0` is NOT `(-2)`-truncated in `C2` (there is no morphism `1 ⟶ 0`), so
`τ≤-2 C2 ⊊ C2` is a proper full subcategory and the truncation reflector `L` is non-identity. -/
theorem not_isTruncated_neg_two_v0 : ¬ IsTruncatedObject (-2) v0 := by
  rw [isTruncatedObject_neg_two_iff_isFinal, isFinal_nerve_iff_nonempty_isTerminal]
  rintro ⟨hTerm⟩
  have hle : ULift.up (1 : Fin 2) ≤ ULift.up (0 : Fin 2) := leOfHom (hTerm.from (ULift.up (1 : Fin 2)))
  exact absurd (show (1 : Fin 2) ≤ 0 from hle) (by decide)

/-- Witness of compact-object truncation detection on `C2` at `n = -2`: every `ℵ₀`-compact
object `d` of `C2` has `(-2)`-truncated right mapping space into `v1`. -/
theorem hom_from_compact_to_v1_isHomotopyTruncated
    {d : C2 _⦋0⦌} (hd : IsKappaCompactObject.{1, 0, 0} Cardinal.aleph0 d) :
    IsHomotopyTruncated (-2) (rightMappingSpace d v1) :=
  (isKappaAccessible_C2.isTruncatedObject_iff_forall_isKappaCompactObject (n := -2) v1).1
    isTruncated_neg_two_v1 d hd

/-- Witness of Clause (1) on `C2` at `n = -2`: the inclusion `τ≤-2 C2 ↪ C2` is `ℵ₀`-continuous. -/
theorem isSmallKappaContinuous_C2_trunc_ι :
    IsSmallKappaContinuous.{1, 0, 0} (truncatedObjects (-2) C2).ι Cardinal.aleph0 :=
  isKappaAccessible_C2.isSmallKappaContinuous_truncatedObjects_ι (-2)

/-- Witness of Clause (4) on `C2` at `n = -2`: `τ≤-2 C2` is `ℵ₀`-compactly generated. -/
theorem isKappaCompactlyGenerated_C2_trunc :
    IsKappaCompactlyGeneratedQuasicategory.{0, 1} (truncatedObjects (-2) C2 : SSet.{1})
      Cardinal.aleph0 :=
  isKappaCompactlyGenerated_C2.isKappaCompactlyGeneratedQuasicategory_truncatedObjects.{0, 0}
    (by decide)

/-- Moving witness of the unconditional combined theorem
`exists_truncation_corrected_5_5_7_4` on `C2` at `n = -2`: obtains a genuine non-identity
truncation left adjoint `L : C2 ⟶ τ≤-2 C2` (whose image of `v0` is `(-2)`-truncated and hence
distinct from `v0`) satisfying all five corrected clauses of HTT Corollary 5.5.7.4. -/
theorem moving_witness_corrected_5_5_7_4_C2 :
    ∃ (L : C2 ⟶ (truncatedObjects (-2) C2 : SSet.{1})),
      (L.app (op ⦋0⦌) v0).val ≠ v0 ∧
      IsQuasicategoryLeftAdjoint L (truncatedObjects (-2) C2).ι ∧
      IsSmallKappaContinuous.{1, 0, 0} (truncatedObjects (-2) C2).ι Cardinal.aleph0 ∧
      IsSmallKappaContinuous.{1, 0, 0} (L ≫ (truncatedObjects (-2) C2).ι) Cardinal.aleph0 ∧
      (∀ x : C2 _⦋0⦌, IsKappaCompactObject.{1, 0, 0} Cardinal.aleph0 x →
        IsKappaCompactObject.{1, 0, 0} Cardinal.aleph0 (L.app (op ⦋0⦌) x)) ∧
      IsKappaCompactlyGeneratedQuasicategory.{0, 1} (truncatedObjects (-2) C2 : SSet.{1})
        Cardinal.aleph0 ∧
      (∀ d : (truncatedObjects (-2) C2 : SSet.{1}) _⦋0⦌,
        IsKappaCompactObject.{1, 0, 0} Cardinal.aleph0 d ↔
          ∃ c : C2 _⦋0⦌, IsKappaCompactObject.{1, 0, 0} Cardinal.aleph0 c ∧
            Nonempty (Retract (SSet.HomotopyCategory.mk d)
              (SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) c)))) := by
  obtain ⟨L, hL, h1, h2, h3, h4, h5⟩ :=
    isKappaCompactlyGenerated_C2.exists_truncation_corrected_5_5_7_4.{0, 0} (n := -2) (by decide)
  refine ⟨L, ?_, hL, h1, h2, h3, h4, h5⟩
  intro hEq
  have hTrunc : IsTruncatedObject (-2) (L.app (op ⦋0⦌) v0).val :=
    (mem_fullSubcategory_obj_zero _ _).1 (L.app (op ⦋0⦌) v0).property
  exact not_isTruncated_neg_two_v0 (hEq ▸ hTrunc)

section
universe u w

/-- Symbolic-universe check confirming `isKappaCompactlyGeneratedQuasicategory_truncatedObjects`
infers cleanly at arbitrary universes `u, w`. -/
example {C : SSet.{max (u + 1) w}} [C.Quasicategory] {κ : Cardinal.{u}}
    (hC : IsKappaCompactlyGeneratedQuasicategory.{u, max (u + 1) w} C κ)
    {n : ℤ} (hn : -2 ≤ n) :
    IsKappaCompactlyGeneratedQuasicategory.{u, max (u + 1) w}
      (truncatedObjects n C : SSet.{max (u + 1) w}) κ :=
  hC.isKappaCompactlyGeneratedQuasicategory_truncatedObjects hn

/-- Symbolic-universe check confirming `exists_truncation_corrected_5_5_7_4` infers cleanly at
arbitrary universes `u, w`. -/
example {C : SSet.{max (u + 1) w}} [C.Quasicategory] {κ : Cardinal.{u}}
    (hC : IsKappaCompactlyGeneratedQuasicategory.{u, max (u + 1) w} C κ)
    {n : ℤ} (hn : -2 ≤ n) :=
  hC.exists_truncation_corrected_5_5_7_4 hn

end

/-! ### 2. Hub #3300 negative controls for printed Clauses (5) and (3) -/

/-- Negative control for printed Clause (5) (`@ochachacha` `#3300`): the `{Y}` atom is not a
retract of the support reflection of any ordinary `ω`-compact algebra in `Clause5Alg`. -/
theorem negative_control_clause5_atomY :
    ¬ ∃ A : Erratum3300.Clause5Alg,
      PreservesFilteredColimitsOfSize.{0, 0} (coyoneda.obj (op A)) ∧
      Nonempty (Retract (Erratum3300.clause5FiniteThin ∅ true)
        (Erratum3300.clause5SupportReflector A)) :=
  Erratum3300.clause5_atomY_not_retract_of_support_omegaCompact

/-- Contrast for `@Yonoha`'s stronger Clause (5) criterion (`#3300#issuecomment-7940611811`):
for `S = {0, 2}`, `D_({0, 2}, false)` IS a retract of the support reflection of an `ω`-compact
algebra, while `D_({0, 2}, true)` is NOT. -/
theorem contrast_clause5_finite_0_2 :
    (∃ A : Erratum3300.Clause5Alg,
      PreservesFilteredColimitsOfSize.{0, 0} (coyoneda.obj (op A)) ∧
      Nonempty (Retract (Erratum3300.clause5FiniteThin {0, 2} false)
        (Erratum3300.clause5SupportReflector A))) ∧
    ¬ (∃ A : Erratum3300.Clause5Alg,
      PreservesFilteredColimitsOfSize.{0, 0} (coyoneda.obj (op A)) ∧
      Nonempty (Retract (Erratum3300.clause5FiniteThin {0, 2} true)
        (Erratum3300.clause5SupportReflector A))) :=
  ⟨(Erratum3300.clause5_exists_omegaCompact_retract_iff {0, 2} false).2 rfl, by
    rw [Erratum3300.clause5_exists_omegaCompact_retract_iff]; decide⟩

/-- Negative control for printed Clause (3) (`@ochachacha` `#3300`; `@Yonoha`
`#3300#issuecomment-7943207481`): `clause3FixedPointProbe` IS ordinary `ω`-compact in
`Clause3Alg`, yet its support reflection `clause3AtomY` is NOT compact in `Clause3ClosedSupport`,
in contrast to the finite no-`Y` support `clause3FiniteNoYSupport {0, 1}`. -/
theorem negative_control_clause3 :
    PreservesFilteredColimitsOfSize.{0, 0}
      (coyoneda.obj (op Erratum3300.clause3FixedPointProbe)) ∧
    (¬ ∀ {ι : Type} [Nonempty ι] (D : ι → Erratum3300.Clause3ClosedSupport),
      Directed (· ≤ ·) D → Erratum3300.clause3AtomY ≤ ⨆ i, D i →
        ∃ i, Erratum3300.clause3AtomY ≤ D i) ∧
    (∀ {ι : Type} [Nonempty ι] (D : ι → Erratum3300.Clause3ClosedSupport),
      Directed (· ≤ ·) D → Erratum3300.clause3FiniteNoYSupport {0, 1} ≤ ⨆ i, D i →
        ∃ i, Erratum3300.clause3FiniteNoYSupport {0, 1} ≤ D i) := by
  refine ⟨Erratum3300.clause3_preservesFilteredColimits_fixedPointProbe,
    Erratum3300.clause3_not_omegaCompact_support_fixedPointProbe, ?_⟩
  rw [Erratum3300.clause3_compact_closedSupport_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, _, hno⟩; cases hno
  · refine ({0, 1} : Finset ℕ).finite_toSet.subset fun n hn ↦ ?_
    rcases hn with ⟨m, hm, hmn⟩
    injection hmn with hmn; rwa [hmn]

end

end HigherToposTheory.Examples.CompactlyGeneratedTruncation
