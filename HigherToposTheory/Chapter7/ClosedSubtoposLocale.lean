module

public import HigherToposTheory.Chapter7.ClosedSubtoposSubterminals
public import HigherToposTheory.Chapter6.ToposFibrations
public import HigherToposTheory.Chapter6.LocalicTopologicalLocalizations
public import HigherToposTheory.Chapter7.ClosedSubtoposLocalization
import all HigherToposTheory.Chapter7.ClosedSubtoposSubterminals
import HigherToposTheory.Chapter5.StronglySaturatedEquivalences
import HigherToposTheory.Chapter6.LocalicPresheafCharacterization
import HigherToposTheory.Chapter6.SliceTopoi

/-!
# The locale of a closed subtopos

[HTT Corollary 7.3.2.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=779). Let `X` be a
0-localic ∞-topos associated to the locale `𝒰` and let `U ∈ 𝒰`. Then `X/U` is a 0-localic
∞-topos associated to the locale `{V ∈ 𝒰 : U ⊆ V}`.

The locale associated to `X` is `Sub(1_X)`, presented here as `SubterminalClasses X`. An
identification of `X` with the locale `𝒰` is an order isomorphism `e : Sub(1_X) ≃o 𝒰`.
The printed proof has two parts.

* The identification of the locale of `X/U` follows from Proposition 7.3.2.7. This is
  `closedComplementLocaleOrderIso`: for every representative `Ũ` of `e⁻¹ U`, the order
  isomorphism of 7.3.2.7 followed by `e` identifies `Sub(1_{X/Ũ})` with `{V ∈ 𝒰 : U ≤ V}`.
  It is proved for every ∞-topos, and more generally for every quasicategory with finite
  limits.
* `X/U` is 0-localic because it is a topological localization of a 0-localic ∞-topos
  (Propositions 7.3.2.3 and 6.4.5.9). `IsLocalic.closedComplement_zeroLocalic_locale` uses
  0-localic ∞-topoi as in `IsLocalic 0` (Definition 6.4.5.8) and topological localizations as in
  `IsTopologicalLocalization` (Definition 6.2.1.4). It proves that the reflector `X ⟶ X/U` is a
  topological localization, from Proposition 7.3.2.3
  (`ClosedSubtoposLocalization.exists_isLeftExact_reflection`,
  `ClosedSubtoposLocalization.invertedArrows_eq_awayClass` and
  `ClosedSubtoposLocalization.isTopological_stronglySaturatedClosure_initialArrowsOver`).
  It takes the exact statement `LocalicStableUnderTopologicalLocalization 0` of
  Proposition 6.4.5.9 as a hypothesis. Proposition 7.3.2.3 is stated for `X : SSet.{u + 1}`,
  so this part is too.

The full corollary is `IsLocalic.closedComplement_zeroLocalic`. It supplies Proposition 6.4.5.9
through `localicStableUnderTopologicalLocalization 0` and has no further hypotheses: every
`U ∈ 𝒰` has a `(-1)`-truncated representative, and for every such representative `Ũ` the closed
subtopos `X/Ũ` is 0-localic with locale `{V ∈ 𝒰 : U ≤ V}`.
-/

public section

open CategoryTheory
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-- An order isomorphism restricts to the upper intervals above corresponding points. -/
@[expose] def orderIsoIci {P Q : Type*} [Preorder P] [Preorder Q] (e : P ≃o Q) (a : P) :
    Set.Ici a ≃o Set.Ici (e a) where
  toFun x := ⟨e x.val, e.le_iff_le.2 x.property⟩
  invFun y := ⟨e.symm y.val, by
    have h := e.symm.le_iff_le.2 y.property
    rwa [e.symm_apply_apply] at h⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_rel_iff' {x y} := e.le_iff_le

@[simp]
theorem orderIsoIci_apply_val {P Q : Type*} [Preorder P] [Preorder Q] (e : P ≃o Q) (a : P)
    (x : Set.Ici a) : (orderIsoIci e a x).val = e x.val :=
  rfl

/-- Every subterminal class has a `(-1)`-truncated representative. -/
theorem subterminalClass_surjective (X : SSet.{u}) :
    Function.Surjective (subterminalClass (C := X)) := by
  intro V
  induction V using Antisymmetrization.ind with
  | _ V => exact ⟨V, rfl⟩

/-- **The locale of a closed subtopos (HTT Corollary 7.3.2.9, second part).** Let `X` have
finite limits and let `e : Sub(1_X) ≃o 𝒰` identify its locale of subterminal classes with `𝒰`.
For a `(-1)`-truncated `Ũ` representing `U = e [Ũ]`, the actual full inclusion of the closed
complement `X/Ũ`, followed by `e`, identifies `Sub(1_{X/Ũ})` with `{V ∈ 𝒰 : U ≤ V}`. -/
@[expose] def closedComplementLocaleOrderIso {X : SSet.{u}} [X.Quasicategory]
    (hX : AdmitsFiniteColimits X.op) {𝒰 : Type v} [PartialOrder 𝒰]
    (e : SubterminalClasses X ≃o 𝒰) (U : SubterminalVertices X) :
    SubterminalClasses (closedComplement U.val : SSet.{u}) ≃o Set.Ici (e (subterminalClass U)) :=
  (closedComplementSubterminalOrderIso U hX).trans (orderIsoIci e _)

/-- On representatives, `closedComplementLocaleOrderIso` applies `e` to the class of the
underlying object of `X`. -/
theorem closedComplementLocaleOrderIso_apply {X : SSet.{u}} [X.Quasicategory]
    (hX : AdmitsFiniteColimits X.op) {𝒰 : Type v} [PartialOrder 𝒰]
    (e : SubterminalClasses X ≃o 𝒰) (U : SubterminalVertices X)
    (V : SubterminalVertices (closedComplement U.val : SSet.{u})) :
    (closedComplementLocaleOrderIso hX e U (subterminalClass V)).val =
      e (subterminalClass ⟨(closedComplement U.val).ι.app _ V.val,
        (isSubterminal_closedComplement_iff U.val hX V.val).1 V.property⟩) := by
  change e (closedComplementSubterminalOrderIso U hX (subterminalClass V)).val = _
  rw [closedComplementSubterminalOrderIso_apply]

/-- **HTT Corollary 7.3.2.9, locale identification, for an ∞-topos.** Let `X` be an ∞-topos
whose locale `Sub(1_X)` is identified with `𝒰` by `e`, and let `U ∈ 𝒰`. Then `U` has a
`(-1)`-truncated representative, and for *every* such representative `Ũ` the locale of the
closed subtopos `X/Ũ` is identified with `{V ∈ 𝒰 : U ≤ V}`. -/
theorem IsInfinityTopos.closedComplement_locale {X : SSet.{max (u + 1) w}}
    (hX : IsInfinityTopos.{u, w} X) {𝒰 : Type v} [PartialOrder 𝒰]
    (e : SubterminalClasses X ≃o 𝒰) (U : 𝒰) :
    (∃ Ũ : SubterminalVertices X, e (subterminalClass Ũ) = U) ∧
      ∀ Ũ : SubterminalVertices X, e (subterminalClass Ũ) = U →
        Nonempty (SubterminalClasses (closedComplement Ũ.val : SSet) ≃o Set.Ici U) := by
  let : X.Quasicategory := hX.quasicategory
  refine ⟨?_, fun Ũ hŨ ↦ ?_⟩
  · obtain ⟨Ũ, hŨ⟩ := subterminalClass_surjective X (e.symm U)
    exact ⟨Ũ, by rw [hŨ, e.apply_symm_apply]⟩
  · subst hŨ
    exact ⟨closedComplementLocaleOrderIso hX.admitsFiniteColimits_op e Ũ⟩

/-- The reflector onto the closed subtopos `X/U` of an ∞-topos is a topological localization
(HTT Definition 6.2.1.4), by HTT Proposition 7.3.2.3: it is a localization functor, and the
morphisms it inverts form the strongly saturated class generated by the arrows `∅ ⟶ V` with
`Map(V, U) ≠ ∅`, which is topological. -/
theorem IsInfinityTopos.exists_isTopologicalLocalization_closedComplement {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (U : X _⦋0⦌) :
    let : X.Quasicategory := hX.quasicategory
    ∃ L : X ⟶ (closedComplement U : SSet.{u + 1}),
      IsQuasicategoryLeftAdjoint L (closedComplement U).ι ∧
        IsTopologicalLocalization.{u + 1, u} L := by
  let : X.Quasicategory := hX.quasicategory
  obtain ⟨L, hL, -⟩ := ClosedSubtoposLocalization.exists_isLeftExact_reflection hX U
  obtain ⟨o, ho⟩ := hasInitialObject_of_admitsSmallColimits hX.admitsSmallColimits
  obtain ⟨h₁, h₂, h₃⟩ :=
    ClosedSubtoposLocalization.isTopological_stronglySaturatedClosure_initialArrowsOver hX U
  have hS : IsTopologicalStronglySaturated.{u + 1, u}
      (ClosedComplementLocality.awayClass.{u + 1, u} o U) := by
    rw [← ClosedSubtoposLocalization.stronglySaturatedClosure_initialArrowsOver ho U]
    exact ⟨h₁, h₂, h₃⟩
  have hinv : invertedArrows L = ClosedComplementLocality.awayClass.{u + 1, u} o U :=
    ClosedSubtoposLocalization.invertedArrows_eq_awayClass hX ho U hL
  refine ⟨L, hL, ⟨_, hL, ClosedComplementSubtopos.closedSubtopos_inclusion_isFullyFaithful U⟩, ?_⟩
  exact hinv ▸ hS

/-- **HTT Corollary 7.3.2.9.** Let `X` be a 0-localic ∞-topos associated to the locale `𝒰`
(through `e : Sub(1_X) ≃o 𝒰`) and let `U ∈ 𝒰`. Then for every `(-1)`-truncated representative
`Ũ` of `U`, the closed subtopos `X/Ũ` is a 0-localic ∞-topos and its locale is
`{V ∈ 𝒰 : U ≤ V}`.

`X/Ũ` is a topological localization of `X` (Proposition 7.3.2.3, through
`exists_isTopologicalLocalization_closedComplement`). It is 0-localic by Proposition 6.4.5.9,
whose exact statement `LocalicStableUnderTopologicalLocalization 0` is the hypothesis
`prop_6_4_5_9`. The locale identification is `closedComplementLocaleOrderIso`
(Proposition 7.3.2.7). `IsLocalic.closedComplement_zeroLocalic` discharges `prop_6_4_5_9`. -/
theorem IsLocalic.closedComplement_zeroLocalic_locale {X : SSet.{u + 1}}
    (prop_6_4_5_9 : LocalicStableUnderTopologicalLocalization.{u, u + 1} 0)
    (hXloc : IsLocalic.{u, u + 1} 0 X) {𝒰 : Type v} [PartialOrder 𝒰]
    (e : SubterminalClasses X ≃o 𝒰) (U : 𝒰) (Ũ : SubterminalVertices X)
    (hŨ : e (subterminalClass Ũ) = U) :
    IsLocalic.{u, u + 1} 0 (closedComplement Ũ.val : SSet.{u + 1}) ∧
      Nonempty (SubterminalClasses (closedComplement Ũ.val : SSet.{u + 1}) ≃o Set.Ici U) := by
  have hX := hXloc.isInfinityTopos
  obtain ⟨L, -, hL⟩ := hX.exists_isTopologicalLocalization_closedComplement Ũ.val
  exact ⟨prop_6_4_5_9 X _ hXloc L hL, (hX.closedComplement_locale e U).2 Ũ hŨ⟩

/-- **HTT Corollary 7.3.2.9.** Let `X` be a 0-localic ∞-topos (`IsLocalic 0`, Definition 6.4.5.8)
associated to the locale `𝒰`, through an order isomorphism `e : Sub(1_X) ≃o 𝒰`, and let `U ∈ 𝒰`.
Then `U` is represented by a `(-1)`-truncated object of `X`, and for every such representative
`Ũ` the closed subtopos `X/Ũ` is a 0-localic ∞-topos associated to the locale
`{V ∈ 𝒰 : U ≤ V}`.

Following the printed proof, `X/Ũ` is a topological localization of `X` (Proposition 7.3.2.3),
hence 0-localic by Proposition 6.4.5.9 (`localicStableUnderTopologicalLocalization 0`). The
locale identification is Proposition 7.3.2.7, through `closedComplementLocaleOrderIso`. -/
theorem IsLocalic.closedComplement_zeroLocalic {X : SSet.{u + 1}}
    (hXloc : IsLocalic.{u, u + 1} 0 X) {𝒰 : Type v} [PartialOrder 𝒰]
    (e : SubterminalClasses X ≃o 𝒰) (U : 𝒰) :
    (∃ Ũ : SubterminalVertices X, e (subterminalClass Ũ) = U) ∧
      ∀ Ũ : SubterminalVertices X, e (subterminalClass Ũ) = U →
        IsLocalic.{u, u + 1} 0 (closedComplement Ũ.val : SSet.{u + 1}) ∧
          Nonempty (SubterminalClasses (closedComplement Ũ.val : SSet.{u + 1}) ≃o Set.Ici U) :=
  ⟨(hXloc.isInfinityTopos.closedComplement_locale e U).1, fun Ũ hŨ ↦
    hXloc.closedComplement_zeroLocalic_locale
      (localicStableUnderTopologicalLocalization.{u, u + 1} 0) e U Ũ hŨ⟩

end

end HigherToposTheory
