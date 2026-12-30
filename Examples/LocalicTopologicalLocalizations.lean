module

import HigherToposTheory.Chapter2.NCategories
import HigherToposTheory.Chapter6.LocalicPresheafCharacterization
import HigherToposTheory.Chapter7.ClosedSubtoposLocale
import HigherToposTheory.Chapter7.OrdinaryNerveFilteredColimits
import Mathlib.CategoryTheory.Limits.Lattice

/-!
# Moving examples for HTT Proposition 6.4.5.9 (localic ∞-topoi and topological localizations)

1. For any small complete lattice `P` (in particular, the 4-element Boolean algebra `Set (Fin 2)`
   of opens of the two-point discrete space) and any Grothendieck topology `J` on `nerve P`,
   `Shv(nerve P, J)` is a `0`-localic (hence `n`-localic) ∞-topos, and every topological
   localization of `Shv(nerve P, J)` is again `0`-localic and equivalent to `Shv(C, J')` for a
   small `0`-category `C` with finite limits.
2. Unconditional **HTT Corollary 7.3.2.9** via `localicStableUnderTopologicalLocalization 0`: for
   every `0`-localic ∞-topos `X` associated to a locale `𝒰` and every `(-1)`-truncated
   representative `Ũ` of `U ∈ 𝒰`, the closed complement subtopos `X/Ũ` is unconditionally
   `0`-localic with locale `{V ∈ 𝒰 : U ≤ V}`, and hence admits a `0`-category site presentation
   with finite limits.
3. For any small ordinary category `E` with finite limits and any Grothendieck topology `J` on
   `nerve E`, `Shv(nerve E, J)` is `1`-localic, and every topological localization of it is again
   `1`-localic (in any ambient universe).
4. The `n = ∞` case (`isInfinityTopos_of_isTopologicalLocalization` /
   `isENatLocalic_of_isTopologicalLocalization ⊤`): for any ∞-topos `X : SSet.{u + 1}` and any
   object `U : X _⦋0⦌`, the closed complement `closedComplement U` is unconditionally an
   `∞`-localic ∞-topos (i.e., an ∞-topos), and concretely every topological localization of
   `𝒫(nerve (Set (Fin 2)))` is an ∞-topos via `n = ⊤`.
-/

open CategoryTheory Limits HigherToposTheory Opposite SSet
open scoped Simplicial

universe u v

namespace HigherToposTheoryExamples.LocalicTopologicalLocalizations

noncomputable section

/-- For any small complete lattice `P` and any Grothendieck topology `J` on `nerve P`, the
sheaf ∞-topos `siteSheaves J` is `n`-localic for every `n : ℕ` (in particular `0`-localic). -/
theorem isLocalic_siteSheaves_completeLattice {P : Type u} [CompleteLattice P]
    (J : InfinityGrothendieckTopology (nerve P)) (n : ℕ) :
    IsLocalic.{u, u + 1} n (siteSheaves J : SSet.{u + 1}) := by
  have hCn : IsNCategory (n : ℤ) (nerve P) :=
    (isNCategory_zero_nerve P).of_le (Int.natCast_nonneg n)
  have hCfin : AdmitsFiniteColimits (nerve P).op :=
    FunctorFilteredColimits.admitsFiniteColimits_op_nerve (A := P)
  exact isLocalic_siteSheaves hCn hCfin J

/-- Concrete 4-object `0`-localic site: for any Grothendieck topology `J` on the nerve of
`Set (Fin 2)` (the opens of the two-point discrete space) and any topological localization
`L : Shv(nerve (Set (Fin 2)), J) ⟶ X'`, `X'` is `0`-localic and admits a `0`-category site
presentation with finite limits. -/
theorem setFin2_sheaves_topologicalLocalization_zeroLocalic
    (J : InfinityGrothendieckTopology (nerve (Set (Fin 2))))
    {X' : SSet.{1}} [X'.Quasicategory]
    (L : (siteSheaves J : SSet.{1}) ⟶ X')
    (hL : let : (siteSheaves J : SSet.{1}).Quasicategory := fullSubcategory_quasicategory _
      IsTopologicalLocalization.{1, 0} L) :
    IsLocalic.{0, 1} 0 X' ∧
      ∃ (C : SSet.{0}) (_ : C.Quasicategory), IsNCategory 0 C ∧ AdmitsFiniteColimits C.op ∧
        ∃ (J' : InfinityGrothendieckTopology C) (e : X' ⟶ (siteSheaves J' : SSet.{1})),
          categoricalEquivalences e := by
  have hLoc : IsLocalic.{0, 1} 0 (siteSheaves J : SSet.{1}) :=
    isLocalic_siteSheaves_completeLattice J 0
  have hX' : IsLocalic.{0, 1} 0 X' :=
    localicStableUnderTopologicalLocalization.{0, 1} 0 _ X' hLoc L hL
  exact ⟨hX', (localicSiteCharacterization.{0} 0 X').1 hX'⟩

/-- Unconditional closed complement of a `(-1)`-truncated object in a `0`-localic ∞-topos
(HTT Corollary 7.3.2.9, `IsLocalic.closedComplement_zeroLocalic`, with Proposition 6.4.5.9):
`closedComplement Ũ.val` is `0`-localic with locale `Set.Ici U`, and categorically equivalent to
`Shv(C, J')` for a small `0`-category `C` with finite limits. -/
theorem closedComplement_zeroLocalic_locale_unconditional {X : SSet.{u + 1}}
    (hXloc : IsLocalic.{u, u + 1} 0 X) {𝒰 : Type v} [PartialOrder 𝒰]
    (e : SubterminalClasses X ≃o 𝒰) (U : 𝒰) (Ũ : SubterminalVertices X)
    (hŨ : e (subterminalClass Ũ) = U) :
    IsLocalic.{u, u + 1} 0 (closedComplement Ũ.val : SSet.{u + 1}) ∧
      Nonempty (SubterminalClasses (closedComplement Ũ.val : SSet.{u + 1}) ≃o Set.Ici U) ∧
      ∃ (C : SSet.{u}) (_ : C.Quasicategory), IsNCategory 0 C ∧ AdmitsFiniteColimits C.op ∧
        ∃ (J' : InfinityGrothendieckTopology C)
          (φ : (closedComplement Ũ.val : SSet.{u + 1}) ⟶ (siteSheaves J' : SSet.{u + 1})),
          categoricalEquivalences φ := by
  obtain ⟨hLoc, hLocale⟩ := (hXloc.closedComplement_zeroLocalic e U).2 Ũ hŨ
  let : (closedComplement Ũ.val : SSet.{u + 1}).Quasicategory := hLoc.isInfinityTopos.quasicategory
  exact ⟨hLoc, hLocale, (localicSiteCharacterization.{u} 0 _).1 hLoc⟩

/-- Concrete closed complement inside `Shv(nerve Bool, J)`: for any Grothendieck topology `J` on
the two-element Boolean algebra `Bool` and any subterminal vertex `Ũ` of `Shv(nerve Bool, J)`,
the closed complement subtopos `closedComplement Ũ.val` is unconditionally `0`-localic. -/
theorem bool_sheaves_closedComplement_zeroLocalic
    (J : InfinityGrothendieckTopology (nerve Bool))
    (Ũ : SubterminalVertices (siteSheaves J : SSet.{1})) :
    IsLocalic.{0, 1} 0 (closedComplement Ũ.val : SSet.{1}) :=
  (closedComplement_zeroLocalic_locale_unconditional
    (isLocalic_siteSheaves_completeLattice J 0) (OrderIso.refl _) (subterminalClass Ũ) Ũ rfl).1

/-- HTT Corollary 7.3.2.9 in full on `Shv(nerve Bool, J)`, with its locale identified with
`Sub(1)` by the identity: every subterminal class `U` has a `(-1)`-truncated representative `Ũ`,
and `closedComplement Ũ.val` is `0`-localic with locale `Set.Ici U`. -/
theorem bool_sheaves_exists_closedComplement_zeroLocalic
    (J : InfinityGrothendieckTopology (nerve Bool))
    (U : SubterminalClasses (siteSheaves J : SSet.{1})) :
    ∃ Ũ : SubterminalVertices (siteSheaves J : SSet.{1}), subterminalClass Ũ = U ∧
      IsLocalic.{0, 1} 0 (closedComplement Ũ.val : SSet.{1}) ∧
        Nonempty (SubterminalClasses (closedComplement Ũ.val : SSet.{1}) ≃o Set.Ici U) := by
  obtain ⟨⟨Ũ, hŨ⟩, h⟩ :=
    (isLocalic_siteSheaves_completeLattice J 0).closedComplement_zeroLocalic (OrderIso.refl _) U
  exact ⟨Ũ, hŨ, h Ũ hŨ⟩

/-- For any small ordinary category `E` with finite limits and any Grothendieck topology `J` on
`nerve E`, every topological localization of `Shv(nerve E, J)` is `1`-localic. -/
theorem isLocalic_one_topologicalLocalization_nerveCategory {E : Type u} [SmallCategory E]
    [HasFiniteLimits E] (J : InfinityGrothendieckTopology (nerve E))
    {X' : SSet.{u + 1}}
    (L : (siteSheaves J : SSet.{u + 1}) ⟶ X')
    (hL : let : (siteSheaves J : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
      IsTopologicalLocalization.{u + 1, u} L) :
    IsLocalic.{u, u + 1} 1 X' := by
  have hLoc : IsLocalic.{u, u + 1} 1 (siteSheaves J : SSet.{u + 1}) :=
    isLocalic_siteSheaves (isNCategory_one_nerve E)
      (FunctorFilteredColimits.admitsFiniteColimits_op_nerve (A := E)) J
  exact localicStableUnderTopologicalLocalization.{u, u + 1} 1 _ X' hLoc L hL

/-- The `n = ∞` case of HTT Proposition 6.4.5.9 applied to closed complements: for every ∞-topos
`X : SSet.{u + 1}` (not assumed `n`-localic for any finite `n`) and every object `U : X _⦋0⦌`,
the closed complement subtopos `closedComplement U` is unconditionally `∞`-localic (an ∞-topos). -/
theorem closedComplement_isENatLocalic_top {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (U : X _⦋0⦌) :
    IsENatLocalic.{u, u + 1} ⊤ (closedComplement U : SSet.{u + 1}) := by
  obtain ⟨L, -, hL⟩ := hX.exists_isTopologicalLocalization_closedComplement U
  exact isENatLocalic_of_isTopologicalLocalization.{u, u + 1} ⊤ hX L hL

/-- Concrete `n = ∞` instance on `Shv(nerve (Set (Fin 2)), J)`: for any vertex `U` of
`Shv(nerve (Set (Fin 2)), J)`, `closedComplement U` is an ∞-topos via the `n = ∞` case of
Proposition 6.4.5.9. -/
theorem setFin2_sheaves_closedComplement_isInfinityTopos
    (J : InfinityGrothendieckTopology (nerve (Set (Fin 2))))
    (U : (siteSheaves J : SSet.{1}) _⦋0⦌) :
    IsInfinityTopos.{0, 1} (closedComplement U : SSet.{1}) :=
  closedComplement_isENatLocalic_top (isLocalic_siteSheaves_completeLattice J 0).isInfinityTopos U

end

end HigherToposTheoryExamples.LocalicTopologicalLocalizations
