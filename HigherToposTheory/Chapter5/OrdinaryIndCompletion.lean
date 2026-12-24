module

public import Mathlib.CategoryTheory.Limits.Indization.Category
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
public import Mathlib.CategoryTheory.RestrictedYoneda
import Mathlib.CategoryTheory.Presentable.Dense

/-!
# Recognizing ordinary Ind-categories

[HTT §5.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=397), April 9, 2017, recalls the
category `Ind(C)` of an ordinary category `C` and illustrates it in Example 5.3.0.1.

Let `i : C ⥤ D` be a fully faithful functor to a category with filtered colimits. Suppose that
the objects `i(X)` are finitely presentable and that every object of `D` is a filtered colimit of
such objects. Then restricted Yoneda is an equivalence from `D` to `Ind C`, and it takes `i` to the
Yoneda embedding of `C` in `Ind C`.

* `IsOrdinaryIndCompletion i`: the hypotheses on `i`.
* `IsOrdinaryIndCompletion.equivalence`: the equivalence `D ≌ Ind C`.
* `IsOrdinaryIndCompletion.equivalenceCompInclusion` and
  `IsOrdinaryIndCompletion.compEquivalence`: its underlying presheaves, and its values on `C`.
* `IsOrdinaryIndCompletion.precomp`: `C` may be replaced by an equivalent category, for example by
  a small model.
* `isOrdinaryIndCompletion_isFinitelyPresentable_ι`: every finitely accessible category is the
  Ind-category of its finitely presentable objects.
-/

public section

open CategoryTheory CategoryTheory.Functor Limits Opposite Presheaf

universe v u₁ u₂ u₃

namespace HigherToposTheory

variable {C : Type u₁} [Category.{v} C] {D : Type u₂} [Category.{v} D]

/-- The functor `i : C ⥤ D` is fully faithful with finitely presentable values, and every object of
`D` is a small filtered colimit of values of `i`, for a diagram in `C`. -/
structure IsOrdinaryIndCompletion (i : C ⥤ D) : Prop where
  full : i.Full
  faithful : i.Faithful
  isFinitelyPresentable_obj (X : C) : IsFinitelyPresentable.{v} (i.obj X)
  exists_isColimit (Y : D) : ∃ (J : Type v) (_ : SmallCategory J) (_ : IsFiltered J) (F : J ⥤ C)
    (α : F ⋙ i ⟶ (Functor.const J).obj Y), Nonempty (IsColimit (Cocone.mk Y α))

namespace IsOrdinaryIndCompletion

variable {i : C ⥤ D}

/-- An equivalent source gives the same completion. -/
theorem precomp (h : IsOrdinaryIndCompletion i) {C' : Type u₃} [Category.{v} C'] (E : C' ⥤ C)
    [E.IsEquivalence] : IsOrdinaryIndCompletion (E ⋙ i) := by
  have := h.full
  have := h.faithful
  refine ⟨inferInstance, inferInstance, fun X ↦ h.isFinitelyPresentable_obj _, fun Y ↦ ?_⟩
  obtain ⟨J, _, _, F, α, ⟨hα⟩⟩ := h.exists_isColimit Y
  let e : (F ⋙ E.asEquivalence.inverse) ⋙ E ⋙ i ≅ F ⋙ i :=
    isoWhiskerLeft F ((associator _ _ _).symm ≪≫
      isoWhiskerRight E.asEquivalence.counitIso i ≪≫ leftUnitor i)
  exact ⟨J, inferInstance, inferInstance, F ⋙ E.asEquivalence.inverse, e.hom ≫ α,
    ⟨(IsColimit.precomposeHomEquiv e (Cocone.mk Y α)).2 hα⟩⟩

private theorem faithful_restrictedYoneda (h : IsOrdinaryIndCompletion i) :
    (restrictedYoneda i).Faithful where
  map_injective {Y Y'} f g hfg := by
    obtain ⟨J, _, _, F, α, ⟨hα⟩⟩ := h.exists_isColimit Y
    exact hα.hom_ext fun j ↦
      ConcreteCategory.congr_hom (NatTrans.congr_app hfg (op (F.obj j))) (α.app j)

private theorem full_restrictedYoneda (h : IsOrdinaryIndCompletion i) :
    (restrictedYoneda i).Full where
  map_surjective {Y Y'} φ := by
    have := h.full
    obtain ⟨J, _, _, F, α, ⟨hα⟩⟩ := h.exists_isColimit Y
    have hφ {A B : C} (q : A ⟶ B) (g : i.obj B ⟶ Y) :
        φ.app (op A) (i.map q ≫ g) = i.map q ≫ φ.app (op B) g :=
      ConcreteCategory.congr_hom (φ.naturality q.op) g
    let s : Cocone (F ⋙ i) := Cocone.mk Y'
      { app j := φ.app (op (F.obj j)) (α.app j)
        naturality j k a := by
          refine (hφ (F.map a) (α.app k)).symm.trans ?_
          have hα' : i.map (F.map a) ≫ α.app k = α.app j :=
            (α.naturality a).trans (Category.comp_id _)
          rw [hα']
          exact (Category.comp_id _).symm }
    refine ⟨hα.desc s, ?_⟩
    ext ⟨X⟩ g
    change i.obj X ⟶ Y at g
    have := h.isFinitelyPresentable_obj X
    obtain ⟨j, p, hp⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hα g
    obtain ⟨q, rfl⟩ := i.map_surjective p
    change g ≫ hα.desc s = φ.app (op X) g
    rw [← hp, Category.assoc, hα.fac]
    exact (hφ q (α.app j)).symm

private theorem preservesFilteredColimits_restrictedYoneda (h : IsOrdinaryIndCompletion i) :
    PreservesFilteredColimitsOfSize.{v, v} (restrictedYoneda i) where
  preserves_filtered_colimits J _ _ := preservesColimitsOfShape_of_evaluation _ J fun X ↦ by
    have := h.isFinitelyPresentable_obj X.unop
    exact inferInstanceAs (PreservesColimitsOfShape J (coyoneda.obj (op (i.obj X.unop))))

noncomputable section

/-- Restricted Yoneda takes the objects of `C` to their representable presheaves. -/
def yonedaIso (h : IsOrdinaryIndCompletion i) :
    yoneda (C := C) ≅ i ⋙ restrictedYoneda i :=
  have := h.full
  have := h.faithful
  NatIso.ofComponents (fun A ↦ NatIso.ofComponents
    (fun B ↦ ((FullyFaithful.ofFullyFaithful i).homEquiv (X := B.unop) (Y := A)).toIso)
    (fun _ ↦ by ext _; exact i.map_comp _ _))
    (fun _ ↦ by ext _ _; exact i.map_comp _ _)

private def isColimitMapCocone (h : IsOrdinaryIndCompletion i) {J : Type v} [SmallCategory J]
    [IsFiltered J] {F : J ⥤ C} {c : Cocone (F ⋙ i)} (hc : IsColimit c) :
    IsColimit ((Cocone.precompose (isoWhiskerLeft F h.yonedaIso).hom).obj
      ((restrictedYoneda i).mapCocone c)) :=
  have := h.preservesFilteredColimits_restrictedYoneda
  (IsColimit.precomposeHomEquiv (isoWhiskerLeft F h.yonedaIso) _).2 (isColimitOfPreserves _ hc)

private theorem isIndObject_restrictedYoneda (h : IsOrdinaryIndCompletion i) (Y : D) :
    IsIndObject ((restrictedYoneda i).obj Y) := by
  obtain ⟨J, _, _, F, α, ⟨hα⟩⟩ := h.exists_isColimit Y
  exact .mk (.ofCocone _ (h.isColimitMapCocone hα))

private def toIndObjects (h : IsOrdinaryIndCompletion i) :
    D ⥤ ObjectProperty.FullSubcategory (IsIndObject (C := C)) :=
  ObjectProperty.lift _ (restrictedYoneda i) h.isIndObject_restrictedYoneda

variable [HasFilteredColimitsOfSize.{v, v} D]

private theorem isEquivalence_toIndObjects (h : IsOrdinaryIndCompletion i) :
    h.toIndObjects.IsEquivalence := by
  have := h.full_restrictedYoneda
  have := h.faithful_restrictedYoneda
  have ff : h.toIndObjects.FullyFaithful :=
    .ofCompFaithful (G := ObjectProperty.ι _) (.ofFullyFaithful (restrictedYoneda i))
  refine ⟨ff.faithful, ff.full, ⟨fun P ↦ ?_⟩⟩
  obtain ⟨p⟩ := P.property.nonempty_presentation
  have : HasColimitsOfShape p.I D := HasFilteredColimitsOfSize.HasColimitsOfShape p.I
  exact ⟨colimit (p.F ⋙ i), ⟨ObjectProperty.isoMk _
    ((h.isColimitMapCocone (colimit.isColimit _)).coconePointUniqueUpToIso p.coconeIsColimit)⟩⟩

/-- The recognition criterion for ordinary Ind-categories. The functor is restricted Yoneda, see
`equivalenceCompInclusion`. -/
def equivalence (h : IsOrdinaryIndCompletion i) : D ≌ Ind C :=
  have := h.isEquivalence_toIndObjects
  h.toIndObjects.asEquivalence.trans (Ind.equivalence C).symm

/-- The presheaf underlying the Ind-object of `Y` is `X ↦ Hom(i(X), Y)`. -/
def equivalenceCompInclusion (h : IsOrdinaryIndCompletion i) :
    h.equivalence.functor ⋙ Ind.inclusion C ≅ restrictedYoneda i :=
  associator _ _ _ ≪≫ isoWhiskerLeft h.toIndObjects ((associator _ _ _).symm ≪≫
    isoWhiskerRight (Ind.equivalence C).counitIso _ ≪≫ leftUnitor _)

/-- The equivalence extends the Yoneda embedding of `C` in `Ind C`. -/
def compEquivalence (h : IsOrdinaryIndCompletion i) :
    i ⋙ h.equivalence.functor ≅ Ind.yoneda :=
  ((Ind.inclusion.fullyFaithful (C := C)).whiskeringRight _).preimageIso
    (associator _ _ _ ≪≫ isoWhiskerLeft i h.equivalenceCompInclusion ≪≫ h.yonedaIso.symm ≪≫
      Ind.yonedaCompInclusion.symm)

end

end IsOrdinaryIndCompletion

/-- A finitely accessible category is the Ind-category of its finitely presentable objects. In
particular this applies to every locally finitely presentable category. -/
theorem isOrdinaryIndCompletion_isFinitelyPresentable_ι [IsFinitelyAccessibleCategory.{v} D] :
    IsOrdinaryIndCompletion (ObjectProperty.isFinitelyPresentable.{v} D).ι where
  full := inferInstance
  faithful := inferInstance
  isFinitelyPresentable_obj X := X.property
  exists_isColimit Y := by
    have : Fact (Cardinal.aleph0.{v}).IsRegular := ⟨Cardinal.isRegular_aleph0⟩
    obtain ⟨J, _, _, ⟨p⟩⟩ := (isCardinalFilteredGenerator_isCardinalPresentable D
      Cardinal.aleph0.{v}).exists_colimitsOfShape Y
    exact ⟨J, inferInstance, isFiltered_of_isCardinalFiltered J Cardinal.aleph0.{v},
      ObjectProperty.lift _ p.diag p.prop_diag_obj, p.ι, ⟨p.isColimit⟩⟩

end HigherToposTheory
