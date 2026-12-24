module

public import HigherToposTheory.Chapter1.EdgeHomotopyCategoryComparison
public import HigherToposTheory.Chapter1.FreeEndomorphismPresentation
public import HigherToposTheory.Chapter2.MinimalModels
public import HigherToposTheory.Chapter2.MinimalQuasicategoryIsomorphisms
public import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
public import HigherToposTheory.Chapter5.LocallySmallQuasicategories
public import HigherToposTheory.Chapter5.SmallCartesianTotal
public import HigherToposTheory.Chapter5.SmallQuasicategoryReplacement
public import Mathlib.CategoryTheory.CodiscreteCategory
public import Mathlib.CategoryTheory.Discrete.Basic

import LeanFormalizations.Quasicategories.CategoricalInverses
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.Quasicategory.TwoTruncated
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.Logic.Small.Set
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Essentially `κ`-small and essentially small `∞`-categories

[HTT Definition 5.4.1.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=439)
(April 9, 2017, printed p. 421).

For an uncountable regular cardinal `κ`, an `∞`-category `C` is *essentially `κ`-small*
(`IsEssentiallyKappaSmall C κ`) if it admits a categorical equivalence from a `κ`-small
quasicategory (condition (3) of Proposition 5.4.1.2). This is literally the predicate
used by HTT Proposition 5.4.1.4 (`exists_smallCategoricalModel_of_cartesianFibration`).
It is equivalent to `κ`-smallness of minimal models (condition (2)) for every cardinal
`κ`, and equivalent to admitting a categorical equivalence from a `κ`-small simplicial
set (`HasKappaSmallPresentation C κ`, condition (4)) whenever `κ` is uncountable and
regular (`exists_isKappaSmall_quasicategory_categoricalEquivalence_iff`).

At `κ = ℵ₀`, conditions (3) and (4) genuinely separate: the nerve of the free
endomorphism monoid (`FreeEndomorphism.Nerve`) has a finite simplicial presentation
(`FreeEndomorphism.presentation`), yet its homotopy category has infinitely many
endomorphisms, so no finite quasicategory can be equivalent to it.

An `∞`-category `C` is *essentially small* relative to a small universe `v`
(`IsEssentiallySmall.{v} C`) if it is essentially `κ`-small for some small uncountable
regular cardinal `κ : Cardinal.{v}`. Enlarging any smaller bound shows that this
agrees with quantifying over all regular cardinals (or all cardinals) in `Cardinal.{v}`,
with `HasKappaSmallPresentation` for some regular `κ : Cardinal.{v}`, and with the
degreewise-small quasicategory predicate `IsEssentiallySmallQuasicategory.{v} C` used
by HTT Proposition 5.4.1.7.

## Positive and negative families

* For any nonempty type `α`, `nerve (Codiscrete α)` is contractible (its terminal map
  has the right lifting property against all monomorphisms), hence categorically
  equivalent to `Δ[0]` and essentially `κ`-small for every infinite cardinal `κ`.
  Taking `α := κ.out` yields a quasicategory that is essentially `κ`-small without being
  `κ`-small.
* For any type `α`, the isomorphism classes of objects of `(nerve (Discrete α)).HomotopyCategory`
  surject onto `α`, so `nerve (Discrete α)` is essentially `κ`-small only when
  `HasCardinalLT α κ`. In particular, `nerve (Discrete κ.out)` is not essentially
  `κ`-small, and `nerve (Discrete (Type v))` is not essentially `v`-small.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (IsKappaSmall isKappaSmall_aleph0_iff)
open scoped Simplicial

universe v u w

namespace HigherToposTheory.EssentiallySmallInfinityCategories

/-! ### Core definitions (HTT Definition 5.4.1.3) -/

/-- **HTT Definition 5.4.1.3** (via condition (3) of Proposition 5.4.1.2).
An `∞`-category `C` is essentially `κ`-small if there exist a `κ`-small quasicategory `Q`
and a categorical equivalence `Q ⟶ C`. This is definitionally the predicate used in
HTT Proposition 5.4.1.4 (`exists_smallCategoricalModel_of_cartesianFibration`). -/
@[expose]
def IsEssentiallyKappaSmall (C : SSet.{u}) (κ : Cardinal.{v}) : Prop :=
  ∃ (Q : SSet.{u}) (g : Q ⟶ C),
    Q.Quasicategory ∧ IsKappaSmall Q κ ∧ SimplicialMap.IsCategoricalEquivalence g

/-- **Condition (4) of HTT Proposition 5.4.1.2.**
`C` admits a categorical equivalence from a `κ`-small simplicial set `K` (not assumed
to be a quasicategory). For uncountable regular `κ` and a quasicategory `C`, this
agrees with `IsEssentiallyKappaSmall C κ`; at `κ = ℵ₀` it is strictly weaker. -/
@[expose]
def HasKappaSmallPresentation (C : SSet.{u}) (κ : Cardinal.{v}) : Prop :=
  ∃ (K : SSet.{u}) (f : K ⟶ C),
    IsKappaSmall K κ ∧ SimplicialMap.IsCategoricalEquivalence f

/-- **HTT Definition 5.4.1.3.**
An `∞`-category `C` is essentially small (with respect to the small universe `v`) if
it is essentially `κ`-small for some small uncountable regular cardinal `κ : Cardinal.{v}`. -/
@[expose]
def IsEssentiallySmall (C : SSet.{u}) : Prop :=
  ∃ κ : Cardinal.{v}, κ.IsRegular ∧ Cardinal.aleph0 < κ ∧ IsEssentiallyKappaSmall C κ

/-! ### Basic properties, monotonicity, and categorical-equivalence invariance -/

/-- Every essentially `κ`-small simplicial set has a `κ`-small simplicial presentation. -/
theorem IsEssentiallyKappaSmall.hasKappaSmallPresentation {C : SSet.{u}} {κ : Cardinal.{v}}
    (h : IsEssentiallyKappaSmall C κ) : HasKappaSmallPresentation C κ := by
  obtain ⟨Q, g, -, hQ, hg⟩ := h
  exact ⟨Q, g, hQ, hg⟩

/-- Every `κ`-small quasicategory is essentially `κ`-small. -/
theorem isEssentiallyKappaSmall_of_isKappaSmall {C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} (hC : IsKappaSmall C κ) : IsEssentiallyKappaSmall C κ :=
  ⟨C, 𝟙 C, inferInstance, hC, .id C⟩

/-- Every `κ`-small simplicial set has a `κ`-small simplicial presentation. -/
theorem hasKappaSmallPresentation_of_isKappaSmall {C : SSet.{u}} {κ : Cardinal.{v}}
    (hC : IsKappaSmall C κ) : HasKappaSmallPresentation C κ :=
  ⟨C, 𝟙 C, hC, .id C⟩

/-- Every finite quasicategory is essentially `κ`-small for every infinite cardinal `κ`. -/
theorem isEssentiallyKappaSmall_of_finite {C : SSet.{u}} [C.Quasicategory] [C.Finite]
    {κ : Cardinal.{v}} (hκ : Cardinal.aleph0 ≤ κ) : IsEssentiallyKappaSmall C κ :=
  isEssentiallyKappaSmall_of_isKappaSmall (hasCardinalLT_of_finite C.N κ hκ)

/-- Essential `κ`-smallness is monotone in `κ`. -/
theorem IsEssentiallyKappaSmall.mono {C : SSet.{u}} {κ τ : Cardinal.{v}}
    (hκτ : κ ≤ τ) (h : IsEssentiallyKappaSmall C κ) : IsEssentiallyKappaSmall C τ := by
  obtain ⟨Q, g, hQcat, hQsmall, hg⟩ := h
  exact ⟨Q, g, hQcat, hQsmall.of_le hκτ, hg⟩

/-- Having a `κ`-small presentation is monotone in `κ`. -/
theorem HasKappaSmallPresentation.mono {C : SSet.{u}} {κ τ : Cardinal.{v}}
    (hκτ : κ ≤ τ) (h : HasKappaSmallPresentation C κ) : HasKappaSmallPresentation C τ := by
  obtain ⟨K, f, hKsmall, hf⟩ := h
  exact ⟨K, f, hKsmall.of_le hκτ, hf⟩

/-- Essential `κ`-smallness is invariant under lifting the cardinal universe. -/
theorem isEssentiallyKappaSmall_lift_iff (C : SSet.{u}) (κ : Cardinal.{v}) :
    IsEssentiallyKappaSmall C (Cardinal.lift.{w} κ) ↔ IsEssentiallyKappaSmall C κ := by
  simp only [IsEssentiallyKappaSmall, IsKappaSmall, hasCardinalLT_lift_iff]

/-- Having a `κ`-small presentation is invariant under lifting the cardinal universe. -/
theorem hasKappaSmallPresentation_lift_iff (C : SSet.{u}) (κ : Cardinal.{v}) :
    HasKappaSmallPresentation C (Cardinal.lift.{w} κ) ↔ HasKappaSmallPresentation C κ := by
  simp only [HasKappaSmallPresentation, IsKappaSmall, hasCardinalLT_lift_iff]

/-- A categorical equivalence between quasicategories has a categorical equivalence inverse. -/
private theorem exists_categoricalEquivalence_inverse {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D}
    (hf : SimplicialMap.IsCategoricalEquivalence f) :
    ∃ g : D ⟶ C, SimplicialMap.IsCategoricalEquivalence g := by
  obtain ⟨g, hfg, hgf⟩ := (SSet.categoricalEquivalences_iff_exists_inverse f).1
    hf.categoricalEquivalences
  exact ⟨g, .of_categoricalEquivalences g
    ((SSet.categoricalEquivalences_iff_exists_inverse g).2 ⟨f, hgf, hfg⟩)⟩

/-- Essential `κ`-smallness transfers forward along any categorical equivalence. -/
theorem IsEssentiallyKappaSmall.of_categoricalEquivalence {C D : SSet.{u}} {κ : Cardinal.{v}}
    {f : C ⟶ D} (hf : SimplicialMap.IsCategoricalEquivalence f)
    (hC : IsEssentiallyKappaSmall C κ) : IsEssentiallyKappaSmall D κ := by
  obtain ⟨Q, g, hQcat, hQsmall, hg⟩ := hC
  exact ⟨Q, g ≫ f, hQcat, hQsmall, hg.comp hf⟩

/-- Essential `κ`-smallness transfers backward along a categorical equivalence of
quasicategories. -/
theorem IsEssentiallyKappaSmall.of_categoricalEquivalence_symm {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {κ : Cardinal.{v}} {f : C ⟶ D}
    (hf : SimplicialMap.IsCategoricalEquivalence f)
    (hD : IsEssentiallyKappaSmall D κ) : IsEssentiallyKappaSmall C κ := by
  obtain ⟨g, hg⟩ := exists_categoricalEquivalence_inverse hf
  exact hD.of_categoricalEquivalence hg

/-- Essential `κ`-smallness is invariant under categorical equivalences between
quasicategories. -/
theorem isEssentiallyKappaSmall_iff_of_categoricalEquivalence {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {κ : Cardinal.{v}} {f : C ⟶ D}
    (hf : SimplicialMap.IsCategoricalEquivalence f) :
    IsEssentiallyKappaSmall C κ ↔ IsEssentiallyKappaSmall D κ :=
  ⟨fun h ↦ h.of_categoricalEquivalence hf, fun h ↦ h.of_categoricalEquivalence_symm hf⟩

/-- Essential `κ`-smallness is invariant under isomorphisms of simplicial sets. -/
theorem isEssentiallyKappaSmall_iff_of_iso {C D : SSet.{u}} {κ : Cardinal.{v}} (e : C ≅ D) :
    IsEssentiallyKappaSmall C κ ↔ IsEssentiallyKappaSmall D κ :=
  ⟨fun h ↦ h.of_categoricalEquivalence (.of_isIso e.hom),
    fun h ↦ h.of_categoricalEquivalence (.of_isIso e.inv)⟩

/-- Having a `κ`-small presentation transfers forward along any categorical equivalence. -/
theorem HasKappaSmallPresentation.of_categoricalEquivalence {C D : SSet.{u}} {κ : Cardinal.{v}}
    {f : C ⟶ D} (hf : SimplicialMap.IsCategoricalEquivalence f)
    (hC : HasKappaSmallPresentation C κ) : HasKappaSmallPresentation D κ := by
  obtain ⟨K, g, hKsmall, hg⟩ := hC
  exact ⟨K, g ≫ f, hKsmall, hg.comp hf⟩

/-- Having a `κ`-small presentation is invariant under categorical equivalences between
quasicategories. -/
theorem hasKappaSmallPresentation_iff_of_categoricalEquivalence {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {κ : Cardinal.{v}} {f : C ⟶ D}
    (hf : SimplicialMap.IsCategoricalEquivalence f) :
    HasKappaSmallPresentation C κ ↔ HasKappaSmallPresentation D κ := by
  constructor
  · exact fun h ↦ h.of_categoricalEquivalence hf
  · intro h
    obtain ⟨g, hg⟩ := exists_categoricalEquivalence_inverse hf
    exact h.of_categoricalEquivalence hg

/-- Having a `κ`-small presentation is invariant under isomorphisms of simplicial sets. -/
theorem hasKappaSmallPresentation_iff_of_iso {C D : SSet.{u}} {κ : Cardinal.{v}} (e : C ≅ D) :
    HasKappaSmallPresentation C κ ↔ HasKappaSmallPresentation D κ :=
  ⟨fun h ↦ h.of_categoricalEquivalence (.of_isIso e.hom),
    fun h ↦ h.of_categoricalEquivalence (.of_isIso e.inv)⟩

/-! ### Equivalences with conditions (2) and (4) of HTT Proposition 5.4.1.2 -/

/-- **HTT Proposition 5.4.1.2, (3) ↔ (4).** For an uncountable regular cardinal `κ`, a
quasicategory is essentially `κ`-small if and only if it admits a `κ`-small simplicial
presentation. -/
theorem isEssentiallyKappaSmall_iff_hasKappaSmallPresentation (C : SSet.{u}) [C.Quasicategory]
    {κ : Cardinal.{v}} (hκreg : κ.IsRegular) (hκ : Cardinal.aleph0 < κ) :
    IsEssentiallyKappaSmall C κ ↔ HasKappaSmallPresentation C κ :=
  exists_isKappaSmall_quasicategory_categoricalEquivalence_iff C hκreg hκ

private theorem isMinimalQuasicategory_chosenMinimalModel (C : SSet.{u}) [C.Quasicategory] :
    let : InnerFibration (terminal.from C) :=
      (SSet.quasicategory_iff_innerFibration C).1 inferInstance
    IsMinimalQuasicategory (minimalModel (terminal.from C)).toSSet := by
  let : InnerFibration (terminal.from C) :=
    (SSet.quasicategory_iff_innerFibration C).1 inferInstance
  change IsMinimalInnerFibration (terminal.from (minimalModel (terminal.from C)).toSSet)
  have w : terminal.from (minimalModel (terminal.from C)).toSSet =
      (minimalModel (terminal.from C)).ι ≫ terminal.from C :=
    terminal.hom_ext _ _
  rw [w]
  exact isMinimalInnerFibration_minimalModel (terminal.from C)

private theorem isCategoricalEquivalence_chosenMinimalModel_ι (C : SSet.{u}) [C.Quasicategory] :
    let : InnerFibration (terminal.from C) :=
      (SSet.quasicategory_iff_innerFibration C).1 inferInstance
    SimplicialMap.IsCategoricalEquivalence (minimalModel (terminal.from C)).ι := by
  let : InnerFibration (terminal.from C) :=
    (SSet.quasicategory_iff_innerFibration C).1 inferInstance
  have h := categoricalEquivalences_minimalModel_pullback (terminal.from C) (𝟙 (⊤_ SSet.{u}))
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  apply SSet.categoricalEquivalences.of_precomp
    (pullback.fst ((minimalModel (terminal.from C)).ι ≫ terminal.from C) (𝟙 (⊤_ SSet.{u})))
    (minimalModel (terminal.from C)).ι (SSet.categoricalEquivalences.of_isIso _)
  have w : pullback.fst ((minimalModel (terminal.from C)).ι ≫ terminal.from C) (𝟙 (⊤_ SSet.{u})) ≫
      (minimalModel (terminal.from C)).ι =
      pullback.map ((minimalModel (terminal.from C)).ι ≫ terminal.from C) (𝟙 (⊤_ SSet.{u}))
        (terminal.from C) (𝟙 (⊤_ SSet.{u})) (minimalModel (terminal.from C)).ι (𝟙 _) (𝟙 _)
        (by simp) (by simp) ≫ pullback.fst (terminal.from C) (𝟙 (⊤_ SSet.{u})) := by
    simp
  rw [w]
  exact SSet.categoricalEquivalences.comp_mem _ _ h (SSet.categoricalEquivalences.of_isIso _)

/-- Every minimal quasicategory equivalent to an essentially `κ`-small quasicategory is
`κ`-small (HTT Proposition 5.4.1.2, (3) ⇒ (2), valid for every cardinal `κ`). -/
theorem isKappaSmall_of_isMinimalQuasicategory {C M : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} (hC : IsEssentiallyKappaSmall C κ) (hM : IsMinimalQuasicategory M)
    {i : M ⟶ C} (hi : SimplicialMap.IsCategoricalEquivalence i) :
    IsKappaSmall M κ := by
  have : InnerFibration (terminal.from M) := hM.1
  have : M.Quasicategory := (SSet.quasicategory_iff_innerFibration M).2 this
  obtain ⟨Q, g, hQcat, hQsmall, hg⟩ := hC
  let : Q.Quasicategory := hQcat
  let : InnerFibration (terminal.from Q) :=
    (SSet.quasicategory_iff_innerFibration Q).1 inferInstance
  have hQmin : IsMinimalQuasicategory (minimalModel (terminal.from Q)).toSSet :=
    isMinimalQuasicategory_chosenMinimalModel Q
  obtain ⟨r, hr⟩ := exists_categoricalEquivalence_inverse hi
  let φ : (minimalModel (terminal.from Q)).toSSet ⟶ M :=
    (minimalModel (terminal.from Q)).ι ≫ g ≫ r
  have hφ : SimplicialMap.IsCategoricalEquivalence φ :=
    (isCategoricalEquivalence_chosenMinimalModel_ι Q).comp (hg.comp hr)
  let : IsIso φ := hQmin.isIso_of_isCategoricalEquivalence hM hφ
  exact (hQsmall.of_mono (minimalModel (terminal.from Q)).ι).of_mono (inv φ)

/-- **HTT Proposition 5.4.1.2, (2) ↔ (3)** (chosen minimal model form, valid for every
cardinal `κ`). -/
theorem isEssentiallyKappaSmall_iff_isKappaSmall_minimalModel (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{v}) :
    let : InnerFibration (terminal.from C) :=
      (SSet.quasicategory_iff_innerFibration C).1 inferInstance
    IsEssentiallyKappaSmall C κ ↔ IsKappaSmall (minimalModel (terminal.from C)).toSSet κ := by
  let : InnerFibration (terminal.from C) :=
    (SSet.quasicategory_iff_innerFibration C).1 inferInstance
  have hMin := isMinimalQuasicategory_chosenMinimalModel C
  have hEq := isCategoricalEquivalence_chosenMinimalModel_ι C
  constructor
  · intro hC
    exact isKappaSmall_of_isMinimalQuasicategory hC hMin hEq
  · intro hSmall
    have : InnerFibration (terminal.from (minimalModel (terminal.from C)).toSSet) := hMin.1
    exact ⟨_, (minimalModel (terminal.from C)).ι,
      (SSet.quasicategory_iff_innerFibration _).2 this, hSmall, hEq⟩

/-- **HTT Proposition 5.4.1.2, (2) ↔ (3)** (universal minimal model form, valid for every
cardinal `κ`). -/
theorem isEssentiallyKappaSmall_iff_forall_minimalModel (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{v}) :
    IsEssentiallyKappaSmall C κ ↔
      ∀ (M : SSet.{u}) (i : M ⟶ C),
        IsMinimalQuasicategory M → SimplicialMap.IsCategoricalEquivalence i → IsKappaSmall M κ := by
  constructor
  · intro hC M i hM hi
    exact isKappaSmall_of_isMinimalQuasicategory hC hM hi
  · intro h
    let : InnerFibration (terminal.from C) :=
      (SSet.quasicategory_iff_innerFibration C).1 inferInstance
    exact (isEssentiallyKappaSmall_iff_isKappaSmall_minimalModel C κ).2
      (h _ _ (isMinimalQuasicategory_chosenMinimalModel C)
        (isCategoricalEquivalence_chosenMinimalModel_ι C))

/-! ### Characterizations of `IsEssentiallySmall` and compatibility with HTT 5.4.1.7 -/

private theorem exists_uncountable_regular_ge (κ : Cardinal.{v}) :
    ∃ τ : Cardinal.{v}, τ.IsRegular ∧ Cardinal.aleph0 < τ ∧ κ ≤ τ := by
  refine ⟨Order.succ (max κ Cardinal.aleph0.{v}),
    Cardinal.isRegular_succ (le_max_right _ _), ?_, ?_⟩
  · exact (le_max_right κ Cardinal.aleph0.{v}).trans_lt (Order.lt_succ _)
  · exact (le_max_left κ Cardinal.aleph0.{v}).trans (Order.le_succ _)

/-- Being essentially `κ`-small for any small cardinal `κ : Cardinal.{v}` implies
`IsEssentiallySmall.{v}`. -/
theorem isEssentiallySmall_of_isEssentiallyKappaSmall {C : SSet.{u}} {κ : Cardinal.{v}}
    (h : IsEssentiallyKappaSmall C κ) : IsEssentiallySmall.{v} C := by
  obtain ⟨τ, hτreg, hτ, hle⟩ := exists_uncountable_regular_ge κ
  exact ⟨τ, hτreg, hτ, h.mono hle⟩

/-- Every `κ`-small quasicategory (for `κ : Cardinal.{v}`) is essentially `v`-small. -/
theorem isEssentiallySmall_of_isKappaSmall {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}}
    (hC : IsKappaSmall C κ) : IsEssentiallySmall.{v} C :=
  isEssentiallySmall_of_isEssentiallyKappaSmall (isEssentiallyKappaSmall_of_isKappaSmall hC)

/-- Every finite quasicategory is essentially `v`-small for every universe `v`. -/
theorem isEssentiallySmall_of_finite {C : SSet.{u}} [C.Quasicategory] [C.Finite] :
    IsEssentiallySmall.{v} C :=
  isEssentiallySmall_of_isEssentiallyKappaSmall
    (isEssentiallyKappaSmall_of_finite (κ := Cardinal.aleph0.{v}) le_rfl)

/-- Quantifying over uncountable regular cardinals in `IsEssentiallySmall` is equivalent
to quantifying over all regular cardinals in `Cardinal.{v}`. -/
theorem isEssentiallySmall_iff_exists_isRegular (C : SSet.{u}) :
    IsEssentiallySmall.{v} C ↔ ∃ κ : Cardinal.{v}, κ.IsRegular ∧ IsEssentiallyKappaSmall C κ :=
  ⟨fun ⟨κ, hreg, _, h⟩ ↦ ⟨κ, hreg, h⟩, fun ⟨_, _, h⟩ ↦
    isEssentiallySmall_of_isEssentiallyKappaSmall h⟩

/-- Quantifying over uncountable regular cardinals in `IsEssentiallySmall` is equivalent
to quantifying over all cardinals in `Cardinal.{v}`. -/
theorem isEssentiallySmall_iff_exists_isEssentiallyKappaSmall (C : SSet.{u}) :
    IsEssentiallySmall.{v} C ↔ ∃ κ : Cardinal.{v}, IsEssentiallyKappaSmall C κ :=
  ⟨fun ⟨κ, _, _, h⟩ ↦ ⟨κ, h⟩, fun ⟨_, h⟩ ↦ isEssentiallySmall_of_isEssentiallyKappaSmall h⟩

/-- For a quasicategory, `IsEssentiallySmall.{v}` is equivalent to admitting a `κ`-small
simplicial presentation for some regular cardinal `κ : Cardinal.{v}` (even if the given
presentation is finite, enlarging the bound to an uncountable regular cardinal yields a
small quasicategory model). -/
theorem isEssentiallySmall_iff_exists_isRegular_presentation (C : SSet.{u}) [C.Quasicategory] :
    IsEssentiallySmall.{v} C ↔
      ∃ κ : Cardinal.{v}, κ.IsRegular ∧ HasKappaSmallPresentation C κ := by
  constructor
  · rintro ⟨κ, hreg, -, h⟩
    exact ⟨κ, hreg, h.hasKappaSmallPresentation⟩
  · rintro ⟨κ, -, h⟩
    obtain ⟨τ, hτreg, hτ, hle⟩ := exists_uncountable_regular_ge κ
    exact ⟨τ, hτreg, hτ,
      (isEssentiallyKappaSmall_iff_hasKappaSmallPresentation C hτreg hτ).2 (h.mono hle)⟩

private theorem hasCardinalLT_degree_of_isKappaSmall {X : SSet.{u}} {κ : Cardinal.{v}}
    [Fact κ.IsRegular] (hX : IsKappaSmall X κ) (n : ℕ) : HasCardinalLT (X _⦋n⦌) κ := by
  have hκ := (Fact.out : κ.IsRegular).aleph0_le
  refine (hasCardinalLT_sigma (fun s : X.N ↦ ⦋n⦌ ⟶ ⦋s.dim⦌) κ hX
    (fun _ ↦ hasCardinalLT_of_finite _ κ hκ)).of_surjective
      (fun ⟨s, f⟩ ↦ X.map f.op s.simplex) ?_
  intro x
  obtain ⟨m, f, _, y, hy⟩ := X.exists_nonDegenerate x
  exact ⟨⟨SSet.N.mk y.1 y.2, f⟩, hy.symm⟩

private theorem functorToTypes_small_of_isKappaSmall {X : SSet.{u}} {κ : Cardinal.{v}}
    (hreg : κ.IsRegular) (hX : IsKappaSmall X κ) : FunctorToTypes.Small.{v} X := by
  let : Fact κ.IsRegular := ⟨hreg⟩
  intro d
  rcases d with ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n => exact (hasCardinalLT_degree_of_isKappaSmall hX n).small

private theorem exists_isKappaSmall_of_functorToTypes_small {X : SSet.{u}}
    (hX : FunctorToTypes.Small.{v} X) :
    ∃ κ : Cardinal.{v}, κ.IsRegular ∧ Cardinal.aleph0 < κ ∧ IsKappaSmall X κ := by
  have hdeg (n : ℕ) : Small.{v} (X _⦋n⦌) := hX (op ⦋n⦌)
  have hN : Small.{v} X.N := by
    refine small_of_injective (f := fun s : X.N ↦ (⟨s.dim, s.simplex⟩ : Σ n : ℕ, X _⦋n⦌)) ?_
    intro x y h
    obtain ⟨n, x, rfl⟩ := x.mk_surjective
    obtain ⟨m, y, rfl⟩ := y.mk_surjective
    have hn : n = m := congrArg Sigma.fst h
    subst m
    have hs : x.val = y.val := eq_of_heq (Sigma.mk.inj h).2
    have hxy : x = y := Subtype.ext hs
    subst hxy
    rfl
  obtain ⟨κ, -, hκ⟩ := HasCardinalLT.exists_regular_cardinal.{v} X.N
  obtain ⟨τ, hτreg, hτ, hle⟩ := exists_uncountable_regular_ge κ
  exact ⟨τ, hτreg, hτ, hκ.of_le hle⟩

/-- **Compatibility with HTT Proposition 5.4.1.7 (`LocallySmallQuasicategories`).**
Being essentially `κ`-small for some small uncountable regular cardinal `κ : Cardinal.{v}`
is equivalent to `IsEssentiallySmallQuasicategory.{v} C` (having a degreewise `v`-small
quasicategory model). -/
theorem isEssentiallySmall_iff_isEssentiallySmallQuasicategory (C : SSet.{u}) :
    IsEssentiallySmall.{v} C ↔ IsEssentiallySmallQuasicategory.{v} C := by
  constructor
  · rintro ⟨κ, hreg, -, Q, g, hQcat, hQsmall, hg⟩
    exact ⟨Q, functorToTypes_small_of_isKappaSmall hreg hQsmall, hQcat, g,
      hg.categoricalEquivalences⟩
  · rintro ⟨D, hDsmall, hDcat, f, hf⟩
    obtain ⟨κ, hreg, hκ, hDκ⟩ := exists_isKappaSmall_of_functorToTypes_small hDsmall
    exact ⟨κ, hreg, hκ, D, f, hDcat, hDκ, .of_categoricalEquivalences f hf⟩

/-- `IsEssentiallySmall.{v}` transfers forward along any categorical equivalence. -/
theorem IsEssentiallySmall.of_categoricalEquivalence {C D : SSet.{u}} {f : C ⟶ D}
    (hf : SimplicialMap.IsCategoricalEquivalence f) (hC : IsEssentiallySmall.{v} C) :
    IsEssentiallySmall.{v} D := by
  obtain ⟨κ, hreg, hκ, h⟩ := hC
  exact ⟨κ, hreg, hκ, h.of_categoricalEquivalence hf⟩

/-- `IsEssentiallySmall.{v}` is invariant under categorical equivalences between
quasicategories. -/
theorem isEssentiallySmall_iff_of_categoricalEquivalence {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D}
    (hf : SimplicialMap.IsCategoricalEquivalence f) :
    IsEssentiallySmall.{v} C ↔ IsEssentiallySmall.{v} D :=
  ⟨fun h ↦ h.of_categoricalEquivalence hf, fun h ↦ by
    obtain ⟨g, hg⟩ := exists_categoricalEquivalence_inverse hf
    exact h.of_categoricalEquivalence hg⟩

/-- `IsEssentiallySmall.{v}` is invariant under isomorphisms of simplicial sets. -/
theorem isEssentiallySmall_iff_of_iso {C D : SSet.{u}} (e : C ≅ D) :
    IsEssentiallySmall.{v} C ↔ IsEssentiallySmall.{v} D :=
  ⟨fun h ↦ h.of_categoricalEquivalence (.of_isIso e.hom),
    fun h ↦ h.of_categoricalEquivalence (.of_isIso e.inv)⟩

/-- **HTT Proposition 5.4.1.7 restated with `IsEssentiallySmall`.**
A quasicategory has essentially `v`-small right mapping spaces if and only if the full
subcategory on every `v`-small set of vertices is essentially `v`-small. -/
theorem locallySmall_iff_fullSubcategory_isEssentiallySmall (C : SSet.{u}) [C.Quasicategory] :
    (∀ x y : C _⦋0⦌, IsEssentiallySmallSpace.{v} (rightMappingSpace x y)) ↔
      ∀ S : Set (C _⦋0⦌), Small.{v} S →
        IsEssentiallySmall.{v}
          (fullSubcategory C (fun x => HomotopyCategory.objEquiv x ∈ S)).toSSet := by
  simpa only [isEssentiallySmall_iff_isEssentiallySmallQuasicategory] using
    locallySmallQuasicategory_iff_fullSubcategory_essentiallySmall.{v} C

/-! ### Compatibility with HTT Proposition 5.4.1.4 (`SmallCartesianTotal`) -/

/-- **HTT Proposition 5.4.1.4** stated directly via `IsEssentiallyKappaSmall`.
For an uncountable regular cardinal `κ`, if `p : X ⟶ S` is a Cartesian fibration over a
quasicategory `S` with essentially `κ`-small base and essentially `κ`-small strict fibers,
then `X` is essentially `κ`-small. -/
theorem isEssentiallyKappaSmall_of_cartesianFibration {X S : SSet.{u}} [S.Quasicategory]
    {p : X ⟶ S} (hp : IsCartesianFibration p) {κ : Cardinal.{v}}
    (hκreg : κ.IsRegular) (hκ : Cardinal.aleph0 < κ)
    (hBase : IsEssentiallyKappaSmall S κ)
    (hFiber : ∀ s : S _⦋0⦌,
      IsEssentiallyKappaSmall (pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)) κ) :
    IsEssentiallyKappaSmall X κ :=
  exists_smallCategoricalModel_of_cartesianFibration hp hκreg hκ hBase hFiber

/-- **Corollary of HTT Proposition 5.4.1.4 for `IsEssentiallySmall`.**
If `p : X ⟶ S` is a Cartesian fibration over an essentially `v`-small quasicategory `S`
whose strict fibers are all essentially `v`-small, then `X` is essentially `v`-small. -/
theorem isEssentiallySmall_of_cartesianFibration {X S : SSet.{u}} [S.Quasicategory]
    {p : X ⟶ S} (hp : IsCartesianFibration p)
    (hBase : IsEssentiallySmall.{v} S)
    (hFiber : ∀ s : S _⦋0⦌,
      IsEssentiallySmall.{v} (pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S))) :
    IsEssentiallySmall.{v} X := by
  obtain ⟨κ₀, -, -, R, r, hRcat, hRsmall, hr⟩ := hBase
  let : R.Quasicategory := hRcat
  let : Small.{v} (R _⦋0⦌) := hRsmall.vertices.small
  let q := pullback.snd p r
  have hq : IsCartesianFibration q :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p r) hp
  have hFibSmall (t : R _⦋0⦌) :
      ∃ κ : Cardinal.{v}, IsEssentiallyKappaSmall
        (pullback q (SSet.const t : (Δ[0] : SSet.{u}) ⟶ R)) κ := by
    let a : (Δ[0] : SSet.{u}) ⟶ R := SSet.const t
    have pb := ((IsPullback.of_hasPullback q a).flip.paste_vert
      (IsPullback.of_hasPullback p r).flip).flip
    have eq : a ≫ r = SSet.const (r.app (op ⦋0⦌) t) := SSet.const_comp t r
    rw [eq] at pb
    obtain ⟨κ, -, -, hκ⟩ := hFiber (r.app (op ⦋0⦌) t)
    exact ⟨κ, (isEssentiallyKappaSmall_iff_of_iso pb.isoPullback).2 hκ⟩
  choose κFib hκFib using hFibSmall
  let κSup : Cardinal.{v} :=
    ⨆ t : Shrink.{v} (R _⦋0⦌), κFib ((equivShrink.{v} (R _⦋0⦌)).symm t)
  obtain ⟨κ, hκreg, hκ, hκle⟩ := exists_uncountable_regular_ge (max κ₀ κSup)
  have hRκ : IsEssentiallyKappaSmall R κ :=
    isEssentiallyKappaSmall_of_isKappaSmall (hRsmall.of_le ((le_max_left _ _).trans hκle))
  have hFibκ (t : R _⦋0⦌) :
      IsEssentiallyKappaSmall (pullback q (SSet.const t : (Δ[0] : SSet.{u}) ⟶ R)) κ := by
    have hle : κFib t ≤ κSup := by
      have h1 := le_ciSup (Cardinal.bddAbove_of_small
        (s := Set.range fun s : Shrink.{v} (R _⦋0⦌) ↦
          κFib ((equivShrink.{v} (R _⦋0⦌)).symm s))) (equivShrink.{v} (R _⦋0⦌) t)
      simpa only [Equiv.symm_apply_apply] using h1
    exact (hκFib t).mono (hle.trans ((le_max_right _ _).trans hκle))
  have hPull : IsEssentiallyKappaSmall (pullback p r) κ :=
    isEssentiallyKappaSmall_of_cartesianFibration hq hκreg hκ hRκ hFibκ
  exact ⟨κ, hκreg, hκ, hPull.of_categoricalEquivalence
    (isCategoricalEquivalence_pullback_fst_of_isCartesianFibration hp hr)⟩

/-! ### Cardinal bounds on homotopy-category isomorphism classes and morphisms -/

/-- If `C` is essentially `κ`-small, then its homotopy category has strictly fewer than
`κ` isomorphism classes of objects. -/
theorem hasCardinalLT_isomorphismClasses_of_isEssentiallyKappaSmall {C : SSet.{u}}
    {κ : Cardinal.{v}} (hC : IsEssentiallyKappaSmall C κ) :
    HasCardinalLT (isomorphismClasses.obj (Cat.of C.HomotopyCategory)) κ := by
  obtain ⟨Q, g, -, hQsmall, hg⟩ := hC
  have : (mapHomotopyCategory g).IsEquivalence := hg.isEquivalence_mapHomotopyCategory
  refine hQsmall.vertices.of_surjective
    (fun q : Q _⦋0⦌ ↦ Quotient.mk (isIsomorphicSetoid C.HomotopyCategory)
      ((mapHomotopyCategory g).obj (HomotopyCategory.mk q))) ?_
  intro z
  refine Quotient.inductionOn z fun c ↦ ?_
  obtain ⟨a, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (mapHomotopyCategory g) c
  induction a using HomotopyCategory.rec with
  | mk q =>
    exact ⟨q, Quotient.sound ⟨e⟩⟩

/-- Every essentially `v`-small simplicial set has a `v`-small set of isomorphism classes
of objects in its homotopy category. -/
theorem small_isomorphismClasses_of_isEssentiallySmall {C : SSet.{u}}
    (hC : IsEssentiallySmall.{v} C) :
    Small.{v} (isomorphismClasses.obj (Cat.of C.HomotopyCategory)) := by
  obtain ⟨_, -, -, h⟩ := hC
  exact (hasCardinalLT_isomorphismClasses_of_isEssentiallyKappaSmall h).small

/-- In a quasicategory, every morphism in the homotopy category is represented by a
single 1-simplex. -/
private theorem exists_edge_homMk {Q : SSet.{u}} [Q.Quasicategory] {x y : Q _⦋0⦌}
    (f : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
    ∃ e : SSet.Edge x y, HomotopyCategory.homMk e = f := by
  let F := toEdgeHomotopyCategory Q
  let G := fromEdgeHomotopyCategory Q
  obtain ⟨e, he⟩ := SSet.Truncated.HomotopyCategory₂.homMk_surjective (F.map f)
  let e' : SSet.Edge x y := ⟨e.edge, e.src_eq, e.tgt_eq⟩
  refine ⟨e', ?_⟩
  have hcomp : F ⋙ G = 𝟭 Q.HomotopyCategory := by
    have h := (homotopyCategoryIsoEdgeHomotopyCategory Q).hom_inv_id
    exact congrArg Cat.Hom.toFunctor h
  have hFG (u : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
      G.map (F.map u) = u := by
    have h1 := Functor.congr_hom hcomp u
    change G.map (F.map u) = eqToHom rfl ≫ u ≫ eqToHom rfl at h1
    simpa only [eqToHom_refl, Category.comp_id, Category.id_comp] using h1
  have hmap : F.map (HomotopyCategory.homMk e') =
      SSet.Truncated.HomotopyCategory₂.homMk e := by
    have he' : e'.toTruncated = e := by cases e; rfl
    rw [← he']
    exact homotopyCategoryIsoEdgeHomotopyCategory_hom_map e'
  exact (hFG _).symm.trans ((congrArg G.map (hmap.trans he)).trans (hFG f))

/-- If `C` is essentially `κ`-small for a regular cardinal `κ` (including `κ = ℵ₀`), then
every hom-set of `C.HomotopyCategory` has cardinality strictly less than `κ`. -/
theorem hasCardinalLT_hom_homotopyCategory_of_isEssentiallyKappaSmall {C : SSet.{u}}
    {κ : Cardinal.{v}} (hreg : κ.IsRegular) (hC : IsEssentiallyKappaSmall C κ)
    (x y : C.HomotopyCategory) :
    HasCardinalLT (x ⟶ y) κ := by
  let : Fact κ.IsRegular := ⟨hreg⟩
  obtain ⟨Q, g, hQcat, hQsmall, hg⟩ := hC
  let : Q.Quasicategory := hQcat
  have : (mapHomotopyCategory g).IsEquivalence := hg.isEquivalence_mapHomotopyCategory
  obtain ⟨a, ⟨ea⟩⟩ := Functor.EssSurj.mem_essImage (mapHomotopyCategory g) x
  obtain ⟨b, ⟨eb⟩⟩ := Functor.EssSurj.mem_essImage (mapHomotopyCategory g) y
  have hEquiv : (a ⟶ b) ≃ (x ⟶ y) :=
    ((mapHomotopyCategory g).asEquivalence.fullyFaithfulFunctor.homEquiv).trans
      { toFun := fun φ ↦ ea.inv ≫ φ ≫ eb.hom
        invFun := fun ψ ↦ ea.hom ≫ ψ ≫ eb.inv
        left_inv := fun φ ↦ by simp
        right_inv := fun ψ ↦ by simp }
  rw [← hasCardinalLT_iff_of_equiv hEquiv]
  induction a using HomotopyCategory.rec with
  | mk q₁ =>
    induction b using HomotopyCategory.rec with
    | mk q₂ =>
      have h1 : HasCardinalLT (Q _⦋1⦌) κ := hasCardinalLT_degree_of_isKappaSmall hQsmall 1
      have hEdge : HasCardinalLT (SSet.Edge q₁ q₂) κ :=
        h1.of_injective (fun e : SSet.Edge q₁ q₂ ↦ e.edge) (fun e₁ e₂ h ↦ by
          cases e₁; cases e₂; cases h; rfl)
      exact hEdge.of_surjective HomotopyCategory.homMk (fun f ↦ exists_edge_homMk f)

/-! ### Sharp `κ = ℵ₀` separation of HTT Proposition 5.4.1.2 (3) and (4) -/

/-- The nerve of the free endomorphism monoid admits an `ℵ₀`-small (finite) simplicial
presentation, namely `FreeEndomorphism.presentation`. -/
theorem hasKappaSmallPresentation_freeEndomorphismNerve_aleph0 :
    HasKappaSmallPresentation FreeEndomorphism.Nerve Cardinal.aleph0.{v} :=
  ⟨FreeEndomorphism.presentation.toSSet, FreeEndomorphism.presentation.ι,
    (isKappaSmall_aleph0_iff _).2 inferInstance,
    FreeEndomorphism.presentation_categoricalEquivalence⟩

/-- The nerve of the free endomorphism monoid is NOT essentially `ℵ₀`-small: no finite
quasicategory can be categorically equivalent to it, because its homotopy category has
infinitely many endomorphisms. This separates condition (4) from condition (3) of HTT
Proposition 5.4.1.2 at `κ = ℵ₀`. -/
theorem not_isEssentiallyKappaSmall_freeEndomorphismNerve_aleph0 :
    ¬ IsEssentiallyKappaSmall FreeEndomorphism.Nerve Cardinal.aleph0.{v} := by
  intro h
  have hFin : Finite (HomotopyCategory.mk FreeEndomorphism.vertex ⟶
      HomotopyCategory.mk FreeEndomorphism.vertex) :=
    (hasCardinalLT_aleph0_iff _).1
      (hasCardinalLT_hom_homotopyCategory_of_isEssentiallyKappaSmall
        Cardinal.isRegular_aleph0 h _ _)
  let F : FreeEndomorphism.Nerve.HomotopyCategory ⥤ FreeEndomorphism.Walking :=
    (nerveFunctorCompHoFunctorIso.hom.app (Cat.of FreeEndomorphism.Walking)).toFunctor
  let G : FreeEndomorphism.Walking ⥤ FreeEndomorphism.Nerve.HomotopyCategory :=
    (nerveFunctorCompHoFunctorIso.inv.app (Cat.of FreeEndomorphism.Walking)).toFunctor
  have hGF : G ⋙ F = 𝟭 FreeEndomorphism.Walking := by
    have h1 := NatTrans.congr_app nerveFunctorCompHoFunctorIso.inv_hom_id
      (Cat.of FreeEndomorphism.Walking)
    exact congrArg Cat.Hom.toFunctor h1
  have hGinj : Function.Injective (fun f : FreeEndomorphism.star ⟶ FreeEndomorphism.star ↦
      G.map f) := by
    intro f₁ f₂ he
    have h1 := Functor.congr_hom hGF f₁
    have h2 := Functor.congr_hom hGF f₂
    have h3 : F.map (G.map f₁) = F.map (G.map f₂) := congrArg F.map he
    simp only [Functor.comp_map, Functor.id_map, eqToHom_refl, Category.comp_id,
      Category.id_comp] at h1 h2
    exact h1.symm.trans (h3.trans h2)
  have hobj : G.obj FreeEndomorphism.star = HomotopyCategory.mk FreeEndomorphism.vertex := by
    induction hG : G.obj FreeEndomorphism.star using HomotopyCategory.rec with
    | mk v =>
      have : v = FreeEndomorphism.vertex := Subsingleton.elim _ _
      subst this
      rfl
  have hFinStar : Finite (FreeEndomorphism.star ⟶ FreeEndomorphism.star) := by
    refine Finite.of_injective (fun f : FreeEndomorphism.star ⟶ FreeEndomorphism.star ↦
      eqToHom hobj.symm ≫ G.map f ≫ eqToHom hobj) ?_
    intro f₁ f₂ he
    apply hGinj
    exact (cancel_epi (eqToHom hobj.symm)).1 ((cancel_mono (eqToHom hobj)).1
      (by simpa only [Category.assoc] using he))
  have hFinNat : Finite ℕ := Finite.of_equiv _ FreeEndomorphism.lengthEquiv
  exact not_finite ℕ

/-- Although `FreeEndomorphism.Nerve` is not essentially `ℵ₀`-small, it is essentially
`v`-small (enlarging the bound to any uncountable regular cardinal discharges the
replacement step). -/
theorem isEssentiallySmall_freeEndomorphismNerve :
    IsEssentiallySmall.{v} FreeEndomorphism.Nerve :=
  (isEssentiallySmall_iff_exists_isRegular_presentation FreeEndomorphism.Nerve).2
    ⟨Cardinal.aleph0.{v}, Cardinal.isRegular_aleph0,
      hasKappaSmallPresentation_freeEndomorphismNerve_aleph0⟩

/-! ### Positive witness family: contractible nerves of codiscrete categories -/

private theorem nerve_codiscrete_ext {α : Type u} {n : ℕ}
    {a b : (nerve (Codiscrete α)) _⦋n⦌}
    (h : ∀ i : Fin (n + 1), a.obj i = b.obj i) : a = b :=
  CategoryTheory.Functor.ext h (fun _ _ _ ↦ Subsingleton.elim _ _)

/-- For any nonempty type `α`, the terminal map of `nerve (Codiscrete α)` has the right
lifting property against all monomorphisms. -/
theorem rlp_monomorphisms_terminal_nerve_codiscrete (α : Type u) [Nonempty α] :
    (monomorphisms SSet.{u}).rlp (terminal.from (nerve (Codiscrete α))) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {f g} sq ↦ ?_⟩
  cases n with
  | zero =>
    let v : (nerve (Codiscrete α)) _⦋0⦌ := ComposableArrows.mk₀ (Codiscrete.mk (Classical.arbitrary α))
    exact CommSq.HasLift.mk' ⟨SSet.const v, SSet.boundary.hom_ext₀, terminal.hom_ext _ _⟩
  | succ n =>
    have hmem (i : Fin (n + 2)) :
        stdSimplex.obj₀Equiv.symm i ∈ (boundary (n + 1) : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
      rw [SSet.boundary_obj_eq_univ 0 (n + 1) (Nat.zero_lt_succ n)]
      trivial
    let vertexFun (i : Fin (n + 2)) : α :=
      (nerveEquiv (f.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm i, hmem i⟩)).as
    let σ : (nerve (Codiscrete α)) _⦋n + 1⦌ := Codiscrete.functor vertexFun
    let l : (Δ[n + 1] : SSet.{u}) ⟶ nerve (Codiscrete α) := SSet.yonedaEquiv.symm σ
    refine CommSq.HasLift.mk' ⟨l, ?_, terminal.hom_ext _ _⟩
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro x
    rcases d with ⟨d⟩
    induction d using SimplexCategory.rec with
    | _ k =>
      apply nerve_codiscrete_ext
      intro t
      let pt : ⦋0⦌ ⟶ ⦋k⦌ := SimplexCategory.const ⦋0⦌ ⦋k⦌ t
      let φ : ⦋k⦌ ⟶ ⦋n + 1⦌ := x.val.down
      have hpt : (boundary (n + 1)).toSSet.map pt.op x =
          ⟨stdSimplex.obj₀Equiv.symm (φ.toOrderHom t), hmem (φ.toOrderHom t)⟩ := by
        apply Subtype.ext
        apply ULift.ext
        apply SimplexCategory.Hom.ext
        ext j
        cases j with
        | mk val hlt =>
          have hv : val = 0 := Nat.lt_one_iff.mp hlt
          subst hv
          rfl
      have hobj_l : (l.app (op ⦋k⦌) x.val).obj t =
          Codiscrete.mk (vertexFun (φ.toOrderHom t)) := by
        change ((nerve (Codiscrete α)).map φ.op σ).obj t = _
        rfl
      have hobj_f : (f.app (op ⦋k⦌) x).obj t =
          nerveEquiv (f.app (op ⦋0⦌) ((boundary (n + 1)).toSSet.map pt.op x)) :=
        congrArg nerveEquiv (NatTrans.naturality_apply f pt.op x).symm
      change (l.app (op ⦋k⦌) x.val).obj t = (f.app (op ⦋k⦌) x).obj t
      rw [hobj_l, hobj_f, hpt]

/-- For any element `a : α`, the point inclusion `Δ[0] ⟶ nerve (Codiscrete α)` at `a` is
a categorical equivalence. -/
theorem isCategoricalEquivalence_const_nerve_codiscrete {α : Type u} (a : α) :
    SimplicialMap.IsCategoricalEquivalence
      (SSet.const (ComposableArrows.mk₀ (Codiscrete.mk a)) :
        (Δ[0] : SSet.{u}) ⟶ nerve (Codiscrete α)) := by
  have : Nonempty α := ⟨a⟩
  have hterm : SimplicialMap.IsCategoricalEquivalence (terminal.from (nerve (Codiscrete α))) :=
    .of_rlp_monomorphisms (rlp_monomorphisms_terminal_nerve_codiscrete α)
  let e : (Δ[0] : SSet.{u}) ≅ ⊤_ SSet.{u} :=
    stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal
  have hterm0 : SimplicialMap.IsCategoricalEquivalence (terminal.from (Δ[0] : SSet.{u})) := by
    have heq : terminal.from (Δ[0] : SSet.{u}) = e.hom := terminal.hom_ext _ _
    rw [heq]
    exact .of_isIso e.hom
  refine hterm.of_postcomp ?_
  have hcomp : (SSet.const (ComposableArrows.mk₀ (Codiscrete.mk a)) :
      (Δ[0] : SSet.{u}) ⟶ nerve (Codiscrete α)) ≫ terminal.from (nerve (Codiscrete α)) =
      terminal.from (Δ[0] : SSet.{u}) :=
    terminal.hom_ext _ _
  rw [hcomp]
  exact hterm0

/-- For any nonempty type `α` and any infinite cardinal `κ`, `nerve (Codiscrete α)` is
essentially `κ`-small. -/
theorem isEssentiallyKappaSmall_nerve_codiscrete (α : Type u) [Nonempty α]
    {κ : Cardinal.{v}} (hκ : Cardinal.aleph0 ≤ κ) :
    IsEssentiallyKappaSmall (nerve (Codiscrete α)) κ :=
  ⟨Δ[0], SSet.const (ComposableArrows.mk₀ (Codiscrete.mk (Classical.arbitrary α))),
    inferInstance, hasCardinalLT_of_finite _ κ hκ,
    isCategoricalEquivalence_const_nerve_codiscrete _⟩

/-- For any nonempty type `α`, `nerve (Codiscrete α)` is essentially `v`-small in every
small universe `v`. -/
theorem isEssentiallySmall_nerve_codiscrete (α : Type u) [Nonempty α] :
    IsEssentiallySmall.{v} (nerve (Codiscrete α)) :=
  isEssentiallySmall_of_isEssentiallyKappaSmall
    (isEssentiallyKappaSmall_nerve_codiscrete α (κ := Cardinal.aleph0.{v}) le_rfl)

/-- `nerve (Codiscrete α)` is not `κ`-small whenever `¬ HasCardinalLT α κ`. -/
theorem not_isKappaSmall_nerve_codiscrete_of_not_hasCardinalLT {α : Type u} {κ : Cardinal.{v}}
    (hα : ¬ HasCardinalLT α κ) : ¬ IsKappaSmall (nerve (Codiscrete α)) κ := by
  intro hSmall
  exact hα (hSmall.vertices.of_injective
    (fun a : α ↦ (ComposableArrows.mk₀ (Codiscrete.mk a) : (nerve (Codiscrete α)) _⦋0⦌))
    (fun a b hab ↦ congrArg (fun x ↦ (nerveEquiv x).as) hab))

/-- For every infinite cardinal `κ`, there exists a quasicategory that is essentially
`κ`-small without being `κ`-small (witnessed by `nerve (Codiscrete κ.out)`). -/
theorem exists_isEssentiallyKappaSmall_not_isKappaSmall {κ : Cardinal.{u}}
    (hκ : Cardinal.aleph0 ≤ κ) :
    ∃ C : SSet.{u}, C.Quasicategory ∧ IsEssentiallyKappaSmall C κ ∧ ¬ IsKappaSmall C κ := by
  have : Nonempty κ.out := by
    rw [← Cardinal.mk_ne_zero_iff, Cardinal.mk_out]
    exact ne_of_gt (Cardinal.aleph0_pos.trans_le hκ)
  refine ⟨nerve (Codiscrete κ.out), inferInstance,
    isEssentiallyKappaSmall_nerve_codiscrete κ.out hκ,
    not_isKappaSmall_nerve_codiscrete_of_not_hasCardinalLT ?_⟩
  rw [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_out]
  exact lt_irrefl κ

/-! ### Negative witness family: nerves of discrete categories -/

/-- If `nerve (Discrete α)` is essentially `κ`-small, then `α` has cardinality strictly
less than `κ`. -/
theorem hasCardinalLT_of_isEssentiallyKappaSmall_nerve_discrete {α : Type u} {κ : Cardinal.{v}}
    (h : IsEssentiallyKappaSmall (nerve (Discrete α)) κ) : HasCardinalLT α κ := by
  have hIso := hasCardinalLT_isomorphismClasses_of_isEssentiallyKappaSmall h
  let F : (nerve (Discrete α)).HomotopyCategory ⥤ Discrete α :=
    (nerveFunctorCompHoFunctorIso.hom.app (Cat.of (Discrete α))).toFunctor
  let G : Discrete α ⥤ (nerve (Discrete α)).HomotopyCategory :=
    (nerveFunctorCompHoFunctorIso.inv.app (Cat.of (Discrete α))).toFunctor
  have hGF : G ⋙ F = 𝟭 (Discrete α) := by
    have h1 := NatTrans.congr_app nerveFunctorCompHoFunctorIso.inv_hom_id (Cat.of (Discrete α))
    exact congrArg Cat.Hom.toFunctor h1
  refine hIso.of_injective
    (fun a : α ↦ Quotient.mk (isIsomorphicSetoid (nerve (Discrete α)).HomotopyCategory)
      (G.obj (Discrete.mk a))) ?_
  intro a b hab
  obtain ⟨e⟩ := Quotient.exact hab
  have he : F.obj (G.obj (Discrete.mk a)) ≅ F.obj (G.obj (Discrete.mk b)) := F.mapIso e
  have ha : F.obj (G.obj (Discrete.mk a)) = Discrete.mk a := Functor.congr_obj hGF _
  have hb : F.obj (G.obj (Discrete.mk b)) = Discrete.mk b := Functor.congr_obj hGF _
  exact Discrete.eq_of_hom ((eqToIso ha).symm ≪≫ he ≪≫ eqToIso hb).hom

/-- `nerve (Discrete α)` is not essentially `κ`-small whenever `¬ HasCardinalLT α κ`. -/
theorem not_isEssentiallyKappaSmall_nerve_discrete_of_not_hasCardinalLT {α : Type u}
    {κ : Cardinal.{v}} (hα : ¬ HasCardinalLT α κ) :
    ¬ IsEssentiallyKappaSmall (nerve (Discrete α)) κ :=
  fun h ↦ hα (hasCardinalLT_of_isEssentiallyKappaSmall_nerve_discrete h)

/-- For every cardinal `κ : Cardinal.{u}`, `nerve (Discrete κ.out)` is a quasicategory
that is not essentially `κ`-small. -/
theorem not_isEssentiallyKappaSmall_nerve_discrete_out (κ : Cardinal.{u}) :
    ¬ IsEssentiallyKappaSmall (nerve (Discrete κ.out)) κ := by
  apply not_isEssentiallyKappaSmall_nerve_discrete_of_not_hasCardinalLT
  rw [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_out]
  exact lt_irrefl κ

/-- `nerve (Discrete α)` is not essentially `v`-small whenever `α` is not `v`-small. -/
theorem not_isEssentiallySmall_nerve_discrete_of_not_small {α : Type u}
    (hα : ¬ Small.{v} α) : ¬ IsEssentiallySmall.{v} (nerve (Discrete α)) := by
  rintro ⟨_, -, -, h⟩
  exact hα (hasCardinalLT_of_isEssentiallyKappaSmall_nerve_discrete h).small

/-- `nerve (Discrete (Type v))` is a quasicategory in `SSet.{v + 1}` that is not
essentially `v`-small. -/
theorem not_isEssentiallySmall_nerve_discrete_type :
    ¬ IsEssentiallySmall.{v} (nerve (Discrete (Type v))) :=
  not_isEssentiallySmall_nerve_discrete_of_not_small not_small_type

end HigherToposTheory.EssentiallySmallInfinityCategories
