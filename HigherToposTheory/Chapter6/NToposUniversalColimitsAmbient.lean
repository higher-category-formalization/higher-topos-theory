module

public import HigherToposTheory.Chapter6.NTopoi
public import HigherToposTheory.Chapter6.SmallUniversalColimits

import HigherToposTheory.Chapter6.NToposUniversalColimits
import HigherToposTheory.Chapter6.RTopPullbacks.PresheafFunctor
import HigherToposTheory.Chapter6.TruncatedPresheafColimits
import HigherToposTheory.Chapter6.UniversalColimitsLocalization
import all HigherToposTheory.Chapter6.InfinityToposDescentAmbient
import all HigherToposTheory.Chapter6.InfinityToposIsSemitopos
import all HigherToposTheory.Chapter6.OneTopoi
import all HigherToposTheory.Chapter6.TruncatedSubcategoryLocalMorphisms

/-!
# Universal colimits in an `n`-topos, in every ambient universe

[HTT Proposition 6.4.4.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=669)
(April 9, 2017, printed pp. 651–652):

> Let `𝒳` be an `n`-topos, `0 ≤ n ≤ ∞`. Then colimits in `𝒳` are universal.

`IsNTopos.{u, v} n X` is defined for `X : SSet.{max (u + 1) v}`, with small diagrams measured by
`u`. `IsNTopos.hasSmallUniversalColimits` proves the proposition for finite `n` in the ambient
universe `u + 1`. Here it is proved for every ambient universe.

By definition `X` is a left exact localization of `τ≤n-1 𝒫(C)` for a small `C`, where `𝒫(C)` is
`PresheafAmbient.presheaves.{u, v} C`, the universe lift of the presheaves
`printedPresheaves C : SSet.{u + 1}`. A universe lift does not change the truncated objects
(`isTruncatedObject_uliftFunctor_iff`), so `τ≤n-1 𝒫(C)` is isomorphic to the lift of
`τ≤n-1 (printedPresheaves C)`. Colimits in `τ≤n-1 (printedPresheaves C)` are universal by
`IsInfinityTopos.hasSmallUniversalColimits_truncatedObjects`, and universality of colimits of
`u`-small shape passes to the lift. Lemma 6.1.3.15 then passes it to the localization `X`, as in
the source.

## Main results

- `IsNTopos.hasSmallUniversalColimits_anyUniverse`: HTT Proposition 6.4.4.6 for finite `n` and
  every `IsNTopos.{u, v}`. For `n = ∞` an `n`-topos is an `∞`-topos, and the statement is
  `IsInfinityTopos.hasSmallUniversalColimits_anyUniverse` (HTT Proposition 6.1.3.10(1)).
- `IsInfinityTopos.hasSmallUniversalColimits_truncatedObjects_anyUniverse`: the case
  `𝒳 = τ≤n-1 𝒴` for an `∞`-topos `𝒴` in any ambient universe.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open TruncatedSubcategoryLocalMorphisms in
/-- **[HTT Proposition 6.4.4.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=669), finite
`n`, every ambient universe.** Colimits in an `n`-topos are universal: pullback functors preserve
colimits of `u`-small shape. For `n = ∞` see
`IsInfinityTopos.hasSmallUniversalColimits_anyUniverse`. -/
theorem IsNTopos.hasSmallUniversalColimits_anyUniverse {n : ℕ} {X : SSet.{max (u + 1) v}}
    (hX : IsNTopos.{u, v} n X) : HasSmallUniversalColimits.{max (u + 1) v, u} X := by
  have : X.Quasicategory := hX.quasicategory
  obtain ⟨C, hC, L, R, hAdj, hR, hL, -⟩ := hX
  -- The truncated presheaves in the universe `u + 1`.
  let P₀ : SSet.{u + 1} := printedPresheaves C
  have hP₀ : IsInfinityTopos.{u, u + 1} P₀ := RTopPullbacks.isInfinityTopos_printedPresheaves C
  let : P₀.Quasicategory := hP₀.quasicategory
  have hm : -2 ≤ (n : ℤ) - 1 := by omega
  let T₀ : SSet.{u + 1} := (truncatedObjects ((n : ℤ) - 1) P₀ : SSet.{u + 1})
  let : T₀.Quasicategory := fullSubcategory_quasicategory _
  have hT₀col : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} T₀ := fun d ↦
    admitsColimitsOfShape_truncatedObjects hP₀ hm d
  have hT₀univ : HasSmallUniversalColimits.{u + 1, u} T₀ :=
    hP₀.hasSmallUniversalColimits_truncatedObjects hm
  -- Their universe lift.
  let U : SSet.{max (u + 1) v} := (SSet.uliftFunctor.{v, u + 1}).obj T₀
  let : U.Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff T₀).2 inferInstance
  have hUcol : PresheafAmbient.AdmitsSmallColimits.{u} U :=
    ulift_admitsSmallColimits.{u, v} hT₀col
  have hUuniv : HasSmallUniversalColimits.{max (u + 1) v, u} U :=
    InfinityToposIsSemitopos.hasSmallUniversalColimits_ulift.{u, v} hT₀col hT₀univ
  -- The truncated objects of the lifted presheaves, the source of the localization `L`.
  let T : SSet.{max (u + 1) v} :=
    (truncatedObjects ((n : ℤ) - 1) (PresheafAmbient.presheaves.{u, v} C)).toSSet
  let : (PresheafAmbient.presheaves.{u, v} C).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff P₀).2 inferInstance
  let : T.Quasicategory := fullSubcategory_quasicategory _
  let e : T ≅ U := truncatedObjectsULiftIso.{v, u + 1} (C := P₀) ((n : ℤ) - 1)
  have hTuniv : HasSmallUniversalColimits.{max (u + 1) v, u} T :=
    InfinityToposIsSemitopos.hasSmallUniversalColimits_of_categoricalEquivalences
      (categoricalEquivalences.of_isIso e.inv) hUcol hUuniv
  -- Lemma 6.1.3.15.
  refine hAdj.hasUniversalColimits_smallShapes_of_leftExact hR hL (fun K _ d ↦ ?_) hTuniv
  obtain ⟨q, hq, hc⟩ := hUcol (d ≫ e.hom)
  refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q ≫ e.inv, ?_⟩,
    (isInfinityColimit_iff_isColimitDiagram d _).2 ?_⟩
  · change simplicialRightConeDiagram.app K ≫ q ≫ e.inv = d
    rw [← Category.assoc, hq, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · rw [Equiv.apply_symm_apply]
    exact (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (categoricalEquivalences.of_isIso e.inv) q).2 hc

/-- **Universal colimits in `τ≤n-1 𝒴`, every ambient universe.** Let `𝒴` be an `∞`-topos and
`n ≥ 0`. Then colimits of `u`-small shape in the `n`-topos `τ≤n-1 𝒴` of `(n - 1)`-truncated
objects are universal. This is the case `𝒳 = τ≤n-1 𝒴` of
[HTT Proposition 6.4.4.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=669). -/
theorem IsInfinityTopos.hasSmallUniversalColimits_truncatedObjects_anyUniverse
    {Y : SSet.{max (u + 1) v}} (hY : IsInfinityTopos.{u, v} Y) (n : ℕ) :
    HasSmallUniversalColimits.{max (u + 1) v, u} (truncatedObjects ((n : ℤ) - 1) Y).toSSet :=
  (hY.isNTopos_truncatedObjects n).hasSmallUniversalColimits_anyUniverse

end

end HigherToposTheory
