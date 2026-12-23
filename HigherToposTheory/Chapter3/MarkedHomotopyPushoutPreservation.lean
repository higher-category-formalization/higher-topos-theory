module

public import HigherToposTheory.Chapter1.HomotopyPushout
public import HigherToposTheory.Chapter3.SharpCategoricalEquivalences
import all HigherToposTheory.Chapter1.HomotopyPushout
import all HigherToposTheory.Chapter3.MarkedCofibrations

public section

open CategoryTheory Limits SSet HomotopicalAlgebra

universe u v w z

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- A functor which preserves the initial object, pushouts, cofibrations,
and weak equivalences carries homotopy pushouts to homotopy pushouts. -/
theorem isHomotopyPushout_map {C : Type u} [Category.{v} C] [ModelCategory C]
    {D : Type w} [Category.{z} D] [ModelCategory D]
    (F : C ⥤ D) [PreservesColimitsOfShape WalkingSpan F] [PreservesColimit (Functor.empty.{0} C) F]
    (hCof : cofibrations C ≤ (cofibrations D).inverseImage F)
    (hW : weakEquivalences C ≤ (weakEquivalences D).inverseImage F)
    {A B E P : C} {f : A ⟶ B} {g : A ⟶ E} {l : B ⟶ P} {r : E ⟶ P}
    {sq : CommSq f g l r} (h : IsHomotopyPushout sq) :
    IsHomotopyPushout (F.map_commSq sq) := by
  have hC {X Y : C} (i : X ⟶ Y) [Cofibration i] : Cofibration (F.map i) :=
    (cofibration_iff _).2 (hCof i (mem_cofibrations i))
  have hWE {X Y : C} (i : X ⟶ Y) [WeakEquivalence i] : WeakEquivalence (F.map i) :=
    (weakEquivalence_iff _).2 (hW i (mem_weakEquivalences i))
  let S := CofibrantSpanResolution.ofSpan f g
  let T : CofibrantSpanResolution (F.map f) (F.map g) :=
    { apex := F.obj S.apex
      left := F.obj S.left
      right := F.obj S.right
      i := F.map S.i
      j := F.map S.j
      π := F.map S.π
      π₀ := F.map S.π₀
      π₁ := F.map S.π₁
      i_π₀ := by rw [← F.map_comp, S.i_π₀, F.map_comp]
      j_π₁ := by rw [← F.map_comp, S.j_π₁, F.map_comp]
      cofibrant_apex := by
        have := S.cofibrant_apex
        exact (isCofibrant_iff_of_isInitial (F.map (initial.to S.apex))
          (initialIsInitial.isInitialObj F)).2 (hC _)
      cofibration_i := by have := S.cofibration_i; exact hC _
      cofibration_j := by have := S.cofibration_j; exact hC _
      weakEquivalence_π := by have := S.weakEquivalence_π; exact hWE _
      weakEquivalence_π₀ := by have := S.weakEquivalence_π₀; exact hWE _
      weakEquivalence_π₁ := by have := S.weakEquivalence_π₁; exact hWE _ }
  let src := IsPushout.map F (IsPushout.of_hasPushout S.i S.j)
  let e := src.isoPushout
  have hw : e.inv ≫ F.map (S.comparison sq) = T.comparison (F.map_commSq sq) := by
    apply pushout.hom_ext
    · change pushout.inl (F.map S.i) (F.map S.j) ≫ e.inv ≫ F.map (S.comparison sq) =
        pushout.inl T.i T.j ≫ T.comparison (F.map_commSq sq)
      rw [CofibrantSpanResolution.inl_comparison, ← Category.assoc, src.inl_isoPushout_inv,
        ← F.map_comp, CofibrantSpanResolution.inl_comparison]
      exact F.map_comp _ _
    · change pushout.inr (F.map S.i) (F.map S.j) ≫ e.inv ≫ F.map (S.comparison sq) =
        pushout.inr T.i T.j ≫ T.comparison (F.map_commSq sq)
      rw [CofibrantSpanResolution.inr_comparison, ← Category.assoc, src.inr_isoPushout_inv,
        ← F.map_comp, CofibrantSpanResolution.inr_comparison]
      exact F.map_comp _ _
  have := (isHomotopyPushout_iff sq S).1 h
  have := hWE (S.comparison sq)
  apply (isHomotopyPushout_iff _ T).2
  rw [← hw]
  infer_instance

/-- In a map of pushout squares, weak equivalences on the three
objects of a cofibrant source span induce a weak equivalence on the
pushout when the target pushout is a homotopy pushout. -/
theorem weakEquivalence_of_isPushout_comparison {C : Type u} [Category.{v} C] [ModelCategory C]
    {A B E P A' B' E' P' : C} {f : A ⟶ B} {g : A ⟶ E} {l : B ⟶ P} {r : E ⟶ P}
    {f' : A' ⟶ B'} {g' : A' ⟶ E'} {l' : B' ⟶ P'} {r' : E' ⟶ P'}
    (h : IsPushout f g l r) (h' : CommSq f' g' l' r') (hp : IsHomotopyPushout h')
    [IsCofibrant A] [Cofibration f] [Cofibration g]
    {a : A ⟶ A'} {b : B ⟶ B'} {e : E ⟶ E'} {p : P ⟶ P'}
    [WeakEquivalence a] [WeakEquivalence b] [WeakEquivalence e]
    (hf : f ≫ b = a ≫ f') (hg : g ≫ e = a ≫ g')
    (hl : l ≫ p = b ≫ l') (hr : r ≫ p = e ≫ r') : WeakEquivalence p := by
  let T : CofibrantSpanResolution f' g' :=
    { apex := A, left := B, right := E, i := f, j := g, π := a, π₀ := b, π₁ := e,
      i_π₀ := hf, j_π₁ := hg, cofibrant_apex := inferInstance, cofibration_i := inferInstance,
      cofibration_j := inferInstance, weakEquivalence_π := inferInstance,
      weakEquivalence_π₀ := inferInstance, weakEquivalence_π₁ := inferInstance }
  let q := h.isoPushout
  have hw : q.inv ≫ p = T.comparison h' := by
    apply pushout.hom_ext
    · change pushout.inl f g ≫ q.inv ≫ p = pushout.inl T.i T.j ≫ T.comparison h'
      rw [CofibrantSpanResolution.inl_comparison, ← Category.assoc, h.inl_isoPushout_inv]
      exact hl
    · change pushout.inr f g ≫ q.inv ≫ p = pushout.inr T.i T.j ≫ T.comparison h'
      rw [CofibrantSpanResolution.inr_comparison, ← Category.assoc, h.inr_isoPushout_inv]
      exact hr
  have := (isHomotopyPushout_iff h' T).1 hp
  exact weakEquivalence_of_precomp_of_fac hw

namespace MarkedSSet

/-- Maximal marking carries Joyal homotopy pushouts to homotopy
pushouts in any model structure with the original absolute
Cartesian cofibrations and weak equivalences. -/
theorem isHomotopyPushout_sharp_map [ModelCategory MarkedSSet.{u}]
    (hCof : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (hW : HomotopicalAlgebra.weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences.{u})
    {A B C D : SSet.{u}} {f : A ⟶ B} {g : A ⟶ C} {l : B ⟶ D} {r : C ⟶ D}
    {sq : CommSq f g l r} (h : let := joyalModelCategory.{u}; IsHomotopyPushout sq) :
    IsHomotopyPushout (sharp.map_commSq sq) := by
  let := joyalModelCategory.{u}
  let := sharpCoreAdjunction.{u}.isLeftAdjoint
  apply isHomotopyPushout_map sharp _ _ h
  · rw [hCof, joyalModelCategory_classes.{u}.1]
    intro X Y k hk
    exact hk
  · rw [hW]
    exact fun _ _ _ hk ↦ absoluteCartesianEquivalences_sharpMap_of_joyalWeakEquivalence hk

/-- Minimal marking carries Joyal homotopy pushouts to homotopy
pushouts for the original absolute Cartesian classes. -/
theorem isHomotopyPushout_flat_map [ModelCategory MarkedSSet.{u}]
    (hCof : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (hW : HomotopicalAlgebra.weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences.{u})
    {A B C D : SSet.{u}} {f : A ⟶ B} {g : A ⟶ C} {l : B ⟶ D} {r : C ⟶ D}
    {sq : CommSq f g l r} (h : let := joyalModelCategory.{u}; IsHomotopyPushout sq) :
    IsHomotopyPushout (flat.map_commSq sq) := by
  let := joyalModelCategory.{u}
  let := flatAdjunction.{u}.isLeftAdjoint
  apply isHomotopyPushout_map flat _ _ h
  · rw [hCof, joyalModelCategory_classes.{u}.1]
    intro X Y k hk
    exact hk
  · rw [hW, joyalModelCategory_classes.{u}.2.1]
    exact fun _ _ k hk ↦ absoluteCartesianEquivalences_flat_map k hk

end MarkedSSet

end

end HigherToposTheory
