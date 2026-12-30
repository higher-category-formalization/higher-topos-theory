module

public import Mathlib.CategoryTheory.HomCongr
public import Mathlib.CategoryTheory.Presentable.Uniformization
public import Mathlib.CategoryTheory.SmallObject.Construction

/-! # Cardinal bounds on the attaching squares in the small object argument -/

@[expose] public section

open CategoryTheory Limits SmallObject

universe w v v' u u' t

namespace HigherToposTheory

/-- A cell is indexed by a generator and the two sides of a commuting square.
Bounds on the generator family and both Hom sets therefore bound the actual
attaching-square type. -/
theorem hasCardinalLT_smallObjectFunctorObjIndex
    {C : Type u} [Category.{v} C] (μ : Cardinal.{w}) [Fact μ.IsRegular]
    {I : Type t} {A B : I → C} (f : ∀ i, A i ⟶ B i) {X Y : C} (p : X ⟶ Y)
    (hI : HasCardinalLT I μ) (hA : ∀ i, HasCardinalLT (A i ⟶ X) μ)
    (hB : ∀ i, HasCardinalLT (B i ⟶ Y) μ) :
    HasCardinalLT (FunctorObjIndex f p) μ := by
  have hμ : Cardinal.aleph0 ≤ μ := (Fact.out : μ.IsRegular).aleph0_le
  refine (hasCardinalLT_sigma (fun i ↦ (A i ⟶ X) × (B i ⟶ Y)) μ hI
    (fun i ↦ hasCardinalLT_prod hμ (hA i) (hB i))).of_injective
    (fun s ↦ ⟨s.i, s.t, s.b⟩) ?_
  rintro ⟨i, a, b, _⟩ ⟨j, a', b', _⟩ e
  cases e
  rfl

/-- The actual target squares for a family of mapped generators are bounded by
the original Hom sets when the receiving arrow has endpoints in the essential
image of the fully faithful functor. No factorization of the receiving arrow is
part of this bound. -/
theorem hasCardinalLT_smallObjectFunctorObjIndex_of_fullyFaithful
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {F : C ⥤ D} (hF : F.FullyFaithful) (μ : Cardinal.{w}) [Fact μ.IsRegular]
    {I : Type t} {A B : I → C} (f : ∀ i, A i ⟶ B i)
    {X Y : C} {X' Y' : D} (p : X' ⟶ Y') (eX : F.obj X ≅ X') (eY : F.obj Y ≅ Y')
    (hI : HasCardinalLT I μ) (hA : ∀ i, HasCardinalLT (A i ⟶ X) μ)
    (hB : ∀ i, HasCardinalLT (B i ⟶ Y) μ) :
    HasCardinalLT (FunctorObjIndex (fun i ↦ F.map (f i)) p) μ := by
  apply hasCardinalLT_smallObjectFunctorObjIndex μ _ p hI
  · intro i
    exact (hasCardinalLT_iff_of_equiv
      (hF.homEquiv.trans (Iso.homCongr (Iso.refl (F.obj (A i))) eX)) μ).1 (hA i)
  · intro i
    exact (hasCardinalLT_iff_of_equiv
      (hF.homEquiv.trans (Iso.homCongr (Iso.refl (F.obj (B i))) eY)) μ).1 (hB i)

/-- A Hom bound from a `κ`-presentable object to the `κ`-presentable core extends
to every `μ`-presentable object when `κ` is sharply below `μ`. -/
theorem hasCardinalLT_hom_of_isCardinalPresentable_of_sharplyLT
    {C : Type u} [Category.{v} C] {κ μ : Cardinal.{w}} [Fact κ.IsRegular] [Fact μ.IsRegular]
    [IsCardinalAccessibleCategory C κ] (hκ : κ.SharplyLT μ) {A X : C}
    [IsCardinalPresentable A κ] [IsCardinalPresentable X μ]
    (hHom : ∀ Z : C, IsCardinalPresentable Z κ → HasCardinalLT (A ⟶ Z) μ) :
    HasCardinalLT (A ⟶ X) μ := by
  obtain ⟨Y, r, J, _, hJ, hsize, ⟨d⟩⟩ := hκ.exists_retract_of_isCardinalPresentable X
  let : IsCardinalFiltered J κ := hJ
  refine (hasCardinalLT_sigma (fun j ↦ A ⟶ d.diag.obj j) μ hsize
    (fun j ↦ hHom _ (d.prop_diag_obj j))).of_surjective
    (fun s ↦ s.2 ≫ d.ι.app s.1 ≫ r.r) ?_
  intro g
  obtain ⟨j, g', hg'⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ d.isColimit (g ≫ r.i)
  refine ⟨⟨j, g'⟩, ?_⟩
  change g' ≫ d.ι.app j ≫ r.r = g
  rw [← Category.assoc, hg', Category.assoc, r.retract, Category.comp_id]

/-- Bounds on the Hom sets of the `κ`-presentable core suffice to bound the
actual attaching-square index at a `μ`-presentable receiving arrow. -/
theorem hasCardinalLT_smallObjectFunctorObjIndex_of_sharplyLT
    {C : Type u} [Category.{v} C] {κ μ : Cardinal.{w}} [Fact κ.IsRegular] [Fact μ.IsRegular]
    [IsCardinalAccessibleCategory C κ] (hκ : κ.SharplyLT μ)
    {I : Type t} {A B : I → C} (f : ∀ i, A i ⟶ B i) {X Y : C} (p : X ⟶ Y)
    [IsCardinalPresentable X μ] [IsCardinalPresentable Y μ]
    (hI : HasCardinalLT I μ) (hA : ∀ i, IsCardinalPresentable (A i) κ)
    (hB : ∀ i, IsCardinalPresentable (B i) κ)
    (hHom : ∀ P Q : C, IsCardinalPresentable P κ → IsCardinalPresentable Q κ →
      HasCardinalLT (P ⟶ Q) μ) : HasCardinalLT (FunctorObjIndex f p) μ := by
  apply hasCardinalLT_smallObjectFunctorObjIndex μ f p hI
  · intro i
    let := hA i
    exact hasCardinalLT_hom_of_isCardinalPresentable_of_sharplyLT hκ
      (fun Q hQ ↦ hHom _ Q (hA i) hQ)
  · intro i
    let := hB i
    exact hasCardinalLT_hom_of_isCardinalPresentable_of_sharplyLT hκ
      (fun Q hQ ↦ hHom _ Q (hB i) hQ)

end HigherToposTheory
