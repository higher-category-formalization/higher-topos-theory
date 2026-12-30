module

public import HigherToposTheory.Chapter5.AccessibleProducts
public import HigherToposTheory.Chapter5.AccessibleCoproducts
public import HigherToposTheory.Chapter5.LiteralAccessibleProducts
import HigherToposTheory.Chapter5.AmbientAccessibleProducts
import HigherToposTheory.Chapter5.ProductColimits
import HigherToposTheory.Chapter6.AccessibleDiagramCategories

/-!
# Small products of presentable quasicategories

[HTT Proposition 5.5.3.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=485)
(April 9, 2017, printed p. 467): if `{C α}` is a small family of presentable ∞-categories,
then the product `∏ α, C α` is presentable.

Presentability is the Book's `IsPresentableQuasicategory` (HTT Definition 5.5.0.1) at smallness
universe `u`, for quasicategories in a common ambient `SSet.{max (u + 1) w}`. The product is the
actual simplicial product of the supplied factors.

The proof follows HTT. The product is accessible by HTT Lemma 5.4.7.2
(`AccessibleProducts.isAccessibleQuasicategory_pi_ambient`). A small diagram `p : K ⟶ ∏ α, C α` has
a colimit in each factor `C α`; these colimit cones assemble to a cone in the product, which
is a colimit because colimits in a product are detected by the projections
(`isColimitDiagram_pi_iff`).

## Main results

* `isPresentableQuasicategory_pi_of_small_ambient`: the index type lies in the ambient universe
  and is `u`-small.
* `isPresentableQuasicategory_pi_ambient`: **HTT Proposition 5.5.3.5**, for an index type
  `A : Type u`. The unsuffixed theorems specialize the ambient to `u + 1`.
* `IsIndAccessible.pi_admitsSmallColimits`: the same, for accessibility in the literal
  `Ind_κ`-presentation form of HTT Definition 5.4.2.1.
-/

public section

open CategoryTheory Limits SSet
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-- A diagram in a product of quasicategories has a colimit as soon as each projected
diagram has one in its factor. Each projection of the resulting cone is colimiting. -/
private theorem exists_productColimitDiagram {I : Type v} {C : I → SSet.{v}}
    {K : SSet.{v}} (p : K ⟶ ∏ᶜ C)
    (h : ∀ i, ∃ c : simplicialRightCone K ⟶ C i,
      simplicialRightConeDiagram.app K ≫ c = p ≫ Pi.π C i ∧ IsColimitDiagram c) :
    ∃ c : simplicialRightCone K ⟶ ∏ᶜ C,
      simplicialRightConeDiagram.app K ≫ c = p ∧ IsColimitDiagram c ∧
        ∀ i, IsColimitDiagram (c ≫ Pi.π C i) := by
  obtain ⟨z, hz⟩ := exists_isInfinityColimit_pi p (fun i ↦ by
    obtain ⟨c, hc, hcol⟩ := h i
    refine ⟨(simplicialUndercategoryVertexEquiv (p ≫ Pi.π C i)).symm ⟨c, hc⟩, ?_⟩
    simpa only [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply] using hcol)
  let c := simplicialUndercategoryVertexEquiv p z
  have hcol : IsColimitDiagram c.val := (isInfinityColimit_iff_isColimitDiagram p z).1 hz
  exact ⟨c.val, c.property, hcol, (isColimitDiagram_pi_iff c.val).1 hcol⟩

/-- The product indexed by `A` agrees with the product indexed by `ULift A`. -/
private def piULiftIso {A : Type u} (C : A → SSet.{max (u + 1) w}) :
    (∏ᶜ fun a : ULift.{max (u + 1) w} A ↦ C a.down) ≅ ∏ᶜ C :=
  Pi.reindex Equiv.ulift C

private theorem smallIndexProductQuasicategory {A : Type u} {C : A → SSet.{max (u + 1) w}}
    (hC : ∀ a, (C a).Quasicategory) : (∏ᶜ C).Quasicategory := by
  let e := piULiftIso C
  let : (∏ᶜ fun a : ULift.{max (u + 1) w} A ↦ C a.down).Quasicategory :=
    quasicategory_pi_of_factors fun a ↦ hC a.down
  let : InnerFibration e.inv := (innerFibration_iff e.inv).2 (innerFibrations.of_isIso e.inv)
  exact quasicategory_of_innerFibration e.inv

/-- A small diagram in a product indexed by `A : Type u` has a colimit as soon as each
projected diagram has one in its factor. This is the colimit step of the proof of HTT
Proposition 5.5.3.5. -/
theorem exists_colimitDiagram_pi_of_smallIndex_ambient
    {A : Type u} {C : A → SSet.{max (u + 1) w}}
    [hQ : ∀ a, (C a).Quasicategory] {K : SSet.{max (u + 1) w}} (p : K ⟶ ∏ᶜ C)
    (h : ∀ a, ∃ c : simplicialRightCone K ⟶ C a,
      simplicialRightConeDiagram.app K ≫ c = p ≫ Pi.π C a ∧ IsColimitDiagram c) :
    ∃ c : simplicialRightCone K ⟶ ∏ᶜ C,
      simplicialRightConeDiagram.app K ≫ c = p ∧ IsColimitDiagram c ∧
        ∀ a, IsColimitDiagram (c ≫ Pi.π C a) := by
  let C' : ULift.{max (u + 1) w} A → SSet.{max (u + 1) w} := fun a ↦ C a.down
  let e := piULiftIso C
  let : (∏ᶜ C').Quasicategory := quasicategory_pi_of_factors fun a ↦ hQ a.down
  let : (∏ᶜ C).Quasicategory := smallIndexProductQuasicategory hQ
  obtain ⟨c', hc', hcol', hπ'⟩ := exists_productColimitDiagram (p ≫ e.inv) fun a ↦ by
    have he : e.inv ≫ Pi.π C' a = Pi.π C a.down := Pi.reindex_inv_π Equiv.ulift C a
    rw [Category.assoc, he]
    exact h a.down
  refine ⟨c' ≫ e.hom, ?_, ?_, fun a ↦ ?_⟩
  · rw [← Category.assoc, hc', Category.assoc, e.inv_hom_id, Category.comp_id]
  · exact (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (categoricalEquivalences.of_isIso e.hom) c').2 hcol'
  · have he : e.hom ≫ Pi.π C a = Pi.π C' (ULift.up a) :=
      Pi.reindex_hom_π Equiv.ulift C (ULift.up a)
    have hq : ((c' ≫ e.hom) ≫ Pi.π C a : simplicialRightCone K ⟶ C a) =
        c' ≫ Pi.π C' (ULift.up a) := by
      rw [Category.assoc, he]
    exact (congrArg (fun q : simplicialRightCone K ⟶ C a ↦ IsColimitDiagram q) hq).mpr
      (hπ' (ULift.up a))

/-- A product of quasicategories admits small colimits if each factor does. -/
private theorem admitsSmallColimits_product {I : Type v} {C : I → SSet.{v}}
    (hC : ∀ i, PresheafAmbient.AdmitsSmallColimits.{u, v} (C i)) :
    PresheafAmbient.AdmitsSmallColimits.{u, v} (∏ᶜ C) := fun p ↦ by
  obtain ⟨c, hc, hcol, -⟩ := exists_productColimitDiagram p fun i ↦ hC i (p ≫ Pi.π C i)
  exact ⟨c, hc, hcol⟩

/-- **HTT Proposition 5.5.3.5**, for an index type in the ambient universe that is `u`-small:
the product of a small family of presentable quasicategories is presentable. -/
theorem isPresentableQuasicategory_pi_of_small_ambient {I : Type (max (u + 1) w)} [Small.{u} I]
    {C : I → SSet.{max (u + 1) w}}
    (hC : ∀ i, IsPresentableQuasicategory.{u, max (u + 1) w} (C i)) :
    IsPresentableQuasicategory.{u, max (u + 1) w} (∏ᶜ C) :=
  ⟨AccessibleProducts.isAccessibleQuasicategory_pi_ambient.{u, w} fun i ↦ (hC i).1,
    admitsSmallColimits_product fun i ↦ (hC i).2⟩

/-- **HTT Proposition 5.5.3.5.** Let `{C α}` be a family of presentable quasicategories indexed
by a small set `A`. Then the product `∏ α, C α` is presentable. -/
theorem isPresentableQuasicategory_pi_ambient {A : Type u} {C : A → SSet.{max (u + 1) w}}
    (hC : ∀ a, IsPresentableQuasicategory.{u, max (u + 1) w} (C a)) :
    IsPresentableQuasicategory.{u, max (u + 1) w} (∏ᶜ C) := by
  let C' : ULift.{max (u + 1) w} A → SSet.{max (u + 1) w} := fun a ↦ C a.down
  have hQ (a : A) : (C a).Quasicategory := (hC a).1.2.choose_spec.1.quasicategory
  let : (∏ᶜ C').Quasicategory := quasicategory_pi_of_factors fun a ↦ hQ a.down
  let : (∏ᶜ C).Quasicategory := smallIndexProductQuasicategory hQ
  exact (isPresentableQuasicategory_pi_of_small_ambient.{u, w} (C := C') fun a ↦ hC a.down)
    |>.of_categoricalEquivalences (categoricalEquivalences.of_isIso (piULiftIso C).hom)

/-! ### Adjacent-universe forms -/

/-- Colimit assembly for factors and diagrams in `SSet.{u + 1}`. -/
theorem exists_colimitDiagram_pi {I : Type (u + 1)} {C : I → SSet.{u + 1}}
    [∀ i, (C i).Quasicategory] {K : SSet.{u + 1}} (p : K ⟶ ∏ᶜ C)
    (h : ∀ i, ∃ c : simplicialRightCone K ⟶ C i,
      simplicialRightConeDiagram.app K ≫ c = p ≫ Pi.π C i ∧ IsColimitDiagram c) :
    ∃ c : simplicialRightCone K ⟶ ∏ᶜ C,
      simplicialRightConeDiagram.app K ≫ c = p ∧ IsColimitDiagram c ∧
        ∀ i, IsColimitDiagram (c ≫ Pi.π C i) :=
  exists_productColimitDiagram p h

/-- Colimit assembly in `SSet.{u + 1}` for an index type `A : Type u`. -/
theorem exists_colimitDiagram_pi_of_smallIndex {A : Type u} {C : A → SSet.{u + 1}}
    [hQ : ∀ a, (C a).Quasicategory] {K : SSet.{u + 1}} (p : K ⟶ ∏ᶜ C)
    (h : ∀ a, ∃ c : simplicialRightCone K ⟶ C a,
      simplicialRightConeDiagram.app K ≫ c = p ≫ Pi.π C a ∧ IsColimitDiagram c) :
    ∃ c : simplicialRightCone K ⟶ ∏ᶜ C,
      simplicialRightConeDiagram.app K ≫ c = p ∧ IsColimitDiagram c ∧
        ∀ a, IsColimitDiagram (c ≫ Pi.π C a) :=
  exists_colimitDiagram_pi_of_smallIndex_ambient.{u, 0} p h

/-- A product of quasicategories in `SSet.{u + 1}` admits small colimits if each factor does. -/
theorem admitsSmallColimits_pi {I : Type (u + 1)} {C : I → SSet.{u + 1}}
    [∀ i, (C i).Quasicategory]
    (hC : ∀ i, PresheafAmbient.AdmitsSmallColimits.{u, u + 1} (C i)) :
    PresheafAmbient.AdmitsSmallColimits.{u, u + 1} (∏ᶜ C) :=
  admitsSmallColimits_product hC

/-- **HTT Proposition 5.5.3.5**, for a `u`-small index type in `Type (u + 1)`. -/
theorem isPresentableQuasicategory_pi_of_small {I : Type (u + 1)} [Small.{u} I]
    {C : I → SSet.{u + 1}} (hC : ∀ i, IsPresentableQuasicategory.{u, u + 1} (C i)) :
    IsPresentableQuasicategory.{u, u + 1} (∏ᶜ C) :=
  isPresentableQuasicategory_pi_of_small_ambient.{u, 0} hC

/-- **HTT Proposition 5.5.3.5**, for an index type `A : Type u` and factors in `SSet.{u + 1}`. -/
theorem isPresentableQuasicategory_pi {A : Type u} {C : A → SSet.{u + 1}}
    (hC : ∀ a, IsPresentableQuasicategory.{u, u + 1} (C a)) :
    IsPresentableQuasicategory.{u, u + 1} (∏ᶜ C) :=
  isPresentableQuasicategory_pi_ambient.{u, 0} hC

/-- **HTT Proposition 5.5.3.5** for accessibility in the literal sense of HTT Definition 5.4.2.1:
if each `C α` is equivalent to `Ind_κ` of a small quasicategory and admits small colimits, then
the same holds for the product. -/
theorem IsIndAccessible.pi_admitsSmallColimits {A : Type u} {C : A → SSet.{u + 1}}
    [∀ a, (C a).Quasicategory] (hC : ∀ a, IsIndAccessible.{u} (C a))
    (hcol : ∀ a, PresheafAmbient.AdmitsSmallColimits.{u, u + 1} (C a)) :
    IsIndAccessible.{u} (∏ᶜ C) ∧ PresheafAmbient.AdmitsSmallColimits.{u, u + 1} (∏ᶜ C) := by
  let := quasicategory_pi_of_smallIndex C
  have h := isPresentableQuasicategory_pi fun a ↦ ⟨(hC a).isAccessibleQuasicategory, hcol a⟩
  obtain ⟨-, τ, hτ⟩ := h.1
  exact ⟨⟨τ, hτ.1.isRegular, hτ.exists_categoricalEquivalence_indObjects⟩, h.2⟩

end

end HigherToposTheory
