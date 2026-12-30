module

public import HigherToposTheory.Chapter6.LiteralAccessibility
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import HigherToposTheory.Chapter4.FatOvercategory
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
import HigherToposTheory.Chapter6.FaceWedgePullbackComparison
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite

/-!
# Overcategories of accessible quasicategories

[HTT Corollary 5.4.6.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=466) (April 9, 2017,
printed pp. 448–449): if `C` is an accessible ∞-category and `p : K ⟶ C` is a diagram indexed by a
small simplicial set `K`, then the ∞-category `C_{/p}` is accessible.

## Main statements

* `IsIndAccessible.simplicialOvercategory`: the corollary, with HTT Definition 5.4.2.1 in the
  hypothesis and in the conclusion.
* `IsIndKappaAccessible.simplicialOvercategory`: if `C` is `κ`-accessible, then `C_{/p}` is
  `κ`-accessible for the same `κ`. There is no condition on the size of `K` relative to `κ`.
* `IsIndKappaAccessible.fatOvercategory`, `IsIndAccessible.fatOvercategory`: the same for the
  ∞-category `C^{/p}`, with which the printed proof works.
* `IsIndKappaAccessible.simplicialOvercategory_of_categoricalEquivalences`,
  `IsIndAccessible.simplicialOvercategory_of_categoricalEquivalences`: it suffices that `K` receives
  a categorical equivalence from a small simplicial set.
* `IsAccessibleQuasicategory.simplicialOvercategory`: the corollary for accessibility in the form
  (3) of HTT Proposition 5.4.2.2, for `C` in any universe.

## Proof

The book writes `C^{/p}` as a fibre product of accessible ∞-categories and uses the closure of
accessible ∞-categories under homotopy fibre products (HTT 5.4.4.3 and 5.4.6.6), at the cost of a
larger cardinal. Here the generators are written down, in `Chapter6/SlicePresentability`. The
projection `C_{/p} ⟶ C` is a right fibration that creates `κ`-filtered colimits. Its fibre over `x`,
the space of cones over `p` with vertex `x`, is essentially small
(`isEssentiallySmallSpace_simplicialOvercategoryFiber`): in this statement `C` can be replaced by
the full subcategory on `x` and the values of `p`, which has a small model. So the objects of
`C_{/p}` over a small ∞-category of `κ`-compact generators of `C` form an essentially small
∞-category. They are `κ`-compact, and generate `C_{/p}` because a `κ`-filtered colimit cone in `C`
lifts to `C_{/p}` with a given vertex.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u v

namespace HigherToposTheory

/-! ### Accessibility in the form of HTT Proposition 5.4.2.2 (3) -/

/-- **HTT Corollary 5.4.6.7** for accessibility in the form (3) of HTT Proposition 5.4.2.2, and for
`C` in any universe. -/
theorem IsAccessibleQuasicategory.simplicialOvercategory {K C : SSet.{v}} [C.Quasicategory]
    (hC : IsAccessibleQuasicategory.{u, v} C) [FunctorToTypes.Small.{u} K] (p : K ⟶ C) :
    IsAccessibleQuasicategory.{u, v} (HigherToposTheory.simplicialOvercategory p) :=
  ⟨isLocallySmallQuasicategory_simplicialOvercategory_of_small hC.1 p, hC.2.imp fun _ hκ ↦
    isKappaAccessibleQuasicategory_simplicialOvercategory_of_small hC.1 hκ p⟩

/-! ### Accessibility in the sense of HTT Definition 5.4.2.1 -/

variable {K K' C : SSet.{u + 1}} [C.Quasicategory] {κ : Cardinal.{u}}

/-- If `C` is `κ`-accessible and `p : K ⟶ C` is a small diagram, then `C_{/p}` is `κ`-accessible.
This is **HTT Corollary 5.4.6.7** with the same regular cardinal. -/
theorem IsIndKappaAccessible.simplicialOvercategory (hC : IsIndKappaAccessible.{u} C κ)
    [FunctorToTypes.Small.{u} K] (p : K ⟶ C) :
    IsIndKappaAccessible.{u} (HigherToposTheory.simplicialOvercategory p) κ := by
  let := quasicategory_simplicialOvercategory p
  have hC' := isIndKappaAccessible_iff.1 hC
  exact isIndKappaAccessible_iff.2 (isKappaAccessibleQuasicategory_simplicialOvercategory_of_small
    (locallySmall_of_isKappaAccessible hC') hC' p)

/-- **HTT Corollary 5.4.6.7.** If `C` is accessible and `p : K ⟶ C` is a small diagram, then
`C_{/p}` is accessible. -/
theorem IsIndAccessible.simplicialOvercategory (hC : IsIndAccessible.{u} C)
    [FunctorToTypes.Small.{u} K] (p : K ⟶ C) :
    IsIndAccessible.{u} (HigherToposTheory.simplicialOvercategory p) := by
  let := quasicategory_simplicialOvercategory p
  exact isIndAccessible_iff.2 ((isIndAccessible_iff.1 hC).simplicialOvercategory p)

/-! ### The ∞-category `C^{/p}` -/

/-- If `C` is `κ`-accessible and `p : K ⟶ C` is a small diagram, then `C^{/p}` is
`κ`-accessible. -/
theorem IsIndKappaAccessible.fatOvercategory (hC : IsIndKappaAccessible.{u} C κ)
    [FunctorToTypes.Small.{u} K] (p : K ⟶ C) :
    IsIndKappaAccessible.{u} (HigherToposTheory.fatOvercategory p) κ := by
  let := quasicategory_simplicialOvercategory p
  let := quasicategory_fatOvercategory p
  exact isIndKappaAccessible_iff.2 (isKappaAccessibleQuasicategory_of_categoricalEquivalences
    (categoricalEquivalences_fatOvercategoryComparison p)
    (isIndKappaAccessible_iff.1 (hC.simplicialOvercategory p)))

/-- **HTT Corollary 5.4.6.7** for the ∞-category `C^{/p}`, to which the printed proof reduces the
statement. -/
theorem IsIndAccessible.fatOvercategory (hC : IsIndAccessible.{u} C)
    [FunctorToTypes.Small.{u} K] (p : K ⟶ C) :
    IsIndAccessible.{u} (HigherToposTheory.fatOvercategory p) := by
  let := quasicategory_simplicialOvercategory p
  let := quasicategory_fatOvercategory p
  exact isIndAccessible_iff.2 ((isIndAccessible_iff.1 hC).simplicialOvercategory p
    |>.of_categoricalEquivalences (categoricalEquivalences_fatOvercategoryComparison p))

/-! ### Essentially small diagrams -/

/-- For a categorical equivalence `e : K' ⟶ K`, the ∞-categories `C_{/p}` and `C_{/(e ≫ p)}` are
both equivalent to the overcategory of the diagram `p' : K.op.op ⟶ C` given by `p`. -/
private theorem exists_categoricalEquivalences_overcategory {K K' C : SSet.{v}} [C.Quasicategory]
    {e : K' ⟶ K} (he : categoricalEquivalences e) (p : K ⟶ C) :
    ∃ (p' : K.op.op ⟶ C)
      (f : HigherToposTheory.simplicialOvercategory p' ⟶
        HigherToposTheory.simplicialOvercategory (e ≫ p))
      (g : HigherToposTheory.simplicialOvercategory p' ⟶
        HigherToposTheory.simplicialOvercategory p),
      categoricalEquivalences f ∧ categoricalEquivalences g := by
  let i : opFunctor.{v} ⋙ opFunctor ≅ 𝟭 _ := opFunctorCompOpFunctorIso
  have key {L : SSet.{v}} (k : L ⟶ K) (hk : categoricalEquivalences k) :
      ∃ f : HigherToposTheory.simplicialOvercategory (i.hom.app K ≫ p) ⟶
        HigherToposTheory.simplicialOvercategory (k ≫ p), categoricalEquivalences f := by
    have hop : IsCofinal (opFunctor.map k) := isCofinal_of_isCategoricalEquivalence
      (.of_categoricalEquivalences _
        ((categoricalEquivalences_op_iff k).2 hk))
    have h :=
      SimplicialObjectRestriction.categoricalEquivalences_overcategoryRestrict_of_iso_op_cofinal
        (i.app L).symm (opFunctor.map k) (i.hom.app K ≫ p) hop
    have hkp : ((i.app L).symm.hom ≫ opFunctor.map (opFunctor.map k)) ≫ i.hom.app K ≫ p =
        k ≫ p := by
      have hn : opFunctor.map (opFunctor.map k) ≫ i.hom.app K = i.hom.app L ≫ k :=
        i.hom.naturality k
      rw [Category.assoc, reassoc_of% hn]
      exact (i.app L).inv_hom_id_assoc _
    rw [← hkp]
    exact ⟨_, h⟩
  obtain ⟨f, hf⟩ := key e he
  have hid := key (𝟙 K) (categoricalEquivalences.id_mem K)
  rw [Category.id_comp] at hid
  obtain ⟨g, hg⟩ := hid
  exact ⟨_, f, g, hf, hg⟩

/-- If `C` is `κ`-accessible and `p : K ⟶ C` is a diagram whose shape `K` receives a categorical
equivalence from a small simplicial set, then `C_{/p}` is `κ`-accessible. -/
theorem IsIndKappaAccessible.simplicialOvercategory_of_categoricalEquivalences
    (hC : IsIndKappaAccessible.{u} C κ) [FunctorToTypes.Small.{u} K'] {e : K' ⟶ K}
    (he : categoricalEquivalences e) (p : K ⟶ C) :
    IsIndKappaAccessible.{u} (HigherToposTheory.simplicialOvercategory p) κ := by
  obtain ⟨p', f, g, hf, hg⟩ := exists_categoricalEquivalences_overcategory he p
  let := quasicategory_simplicialOvercategory p
  let := quasicategory_simplicialOvercategory p'
  let := quasicategory_simplicialOvercategory (e ≫ p)
  obtain ⟨f', hf₁, hf₂⟩ := (categoricalEquivalences_iff_exists_inverse f).1 hf
  exact isIndKappaAccessible_iff.2 (isKappaAccessibleQuasicategory_of_categoricalEquivalences
    (categoricalEquivalences.comp_mem _ _
      ((categoricalEquivalences_iff_exists_inverse f').2 ⟨f, hf₂, hf₁⟩) hg)
    (isIndKappaAccessible_iff.1 (hC.simplicialOvercategory (e ≫ p))))

/-- **HTT Corollary 5.4.6.7** for a diagram whose shape `K` receives a categorical equivalence from
a small simplicial set. -/
theorem IsIndAccessible.simplicialOvercategory_of_categoricalEquivalences
    (hC : IsIndAccessible.{u} C) [FunctorToTypes.Small.{u} K'] {e : K' ⟶ K}
    (he : categoricalEquivalences e) (p : K ⟶ C) :
    IsIndAccessible.{u} (HigherToposTheory.simplicialOvercategory p) :=
  hC.imp fun _ hκ ↦ hκ.simplicialOvercategory_of_categoricalEquivalences he p

end HigherToposTheory
