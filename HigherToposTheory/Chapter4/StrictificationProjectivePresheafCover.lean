module

public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
import Mathlib.AlgebraicTopology.ModelCategory.Instances
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import HigherToposTheory.Chapter4.StrictificationFreeCellAttachment

/-!
# Strict covers in projective simplicial diagram models

Uncurrying lets us make a strict factorization in the projective model on
the product index. Currying returns a pointwise factorization in the original
projective simplicial diagram model.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory

noncomputable section

universe u

attribute [local instance] kanQuillenModelCategory projectiveKanQuillenModelCategory

variable {I J : Type u} [SmallCategory I] [SmallCategory J]

/-- A comparison of strict diagrams in the projective Kan–Quillen diagram
model factors by pointwise trivial cofibrations followed by pointwise
fibrations. The construction uses the mounted model on the product index. -/
theorem exists_pointwiseTrivialCofibration_fibration_of_projectiveKanQuillen
    {X Y : I ⥤ J ⥤ SSet.{u}} (η : X ⟶ Y) :
    ∃ (Q : I ⥤ J ⥤ SSet.{u}) (a : X ⟶ Q) (b : Q ⟶ Y), a ≫ b = η ∧
      (∀ k, trivialCofibrations (J ⥤ SSet.{u}) (a.app k)) ∧
      ∀ k, Fibration (b.app k) := by
  let e : (I ⥤ J ⥤ SSet.{u}) ≌ (I × J ⥤ SSet.{u}) := Functor.currying
  let d := factorizationData (trivialCofibrations (I × J ⥤ SSet.{u}))
    (fibrations (I × J ⥤ SSet.{u})) (e.functor.map η)
  let a := (e.unitIso.app X).hom ≫ e.inverse.map d.i
  let b := e.inverse.map d.p ≫ (e.unitIso.app Y).inv
  have fac : a ≫ b = η := by
    change ((e.unitIso.app X).hom ≫ e.inverse.map d.i) ≫
      e.inverse.map d.p ≫ (e.unitIso.app Y).inv = η
    rw [Category.assoc, ← Category.assoc (e.inverse.map d.i), ← e.inverse.map_comp, d.fac]
    have naturality := e.unitIso.hom.naturality η
    change η ≫ (e.unitIso.app Y).hom =
      (e.unitIso.app X).hom ≫ e.inverse.map (e.functor.map η) at naturality
    rw [← Category.assoc, ← naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have uncurried_a : e.functor.map a ≫ (e.counitIso.app d.Z).hom = d.i := by
    change e.functor.map ((e.unitIso.app X).hom ≫ e.inverse.map d.i) ≫ _ = _
    have naturality := e.counitIso.hom.naturality d.i
    change e.functor.map (e.inverse.map d.i) ≫ (e.counitIso.app d.Z).hom =
      (e.counitIso.app (e.functor.obj X)).hom ≫ d.i at naturality
    have triangle : e.functor.map (e.unitIso.app X).hom ≫
        (e.counitIso.app (e.functor.obj X)).hom = 𝟙 _ := e.functor_unitIso_comp X
    rw [e.functor.map_comp, Category.assoc, naturality, ← Category.assoc, triangle, Category.id_comp]
  have ha : (projectiveFibrations I (J ⥤ SSet.{u})).llp a := by
    intro P R g hg
    have hg' : projectiveFibrations (I × J) SSet.{u} (e.functor.map g) := by
      intro k
      have h := hg k.1
      rw [projectiveKanQuillenModelCategory_fibrations] at h
      exact h k.2
    have hg'' : fibrations (I × J ⥤ SSet.{u}) (e.functor.map g) := by
      rwa [projectiveKanQuillenModelCategory_fibrations]
    have h := hasLiftingProperty_of_wfs d.i (e.functor.map g) d.hi hg''
    apply (e.functor.hasLiftingProperty_iff_of_isEquivalence a g).1
    exact (HasLiftingProperty.iff_of_arrow_iso_left
      (Arrow.isoMk' (e.functor.map a) d.i (Iso.refl _) (e.counitIso.app d.Z) (by
        simpa only [Iso.refl_hom, Category.id_comp] using uncurried_a.symm)) _).2 h
  have hp : projectiveFibrations (I × J) SSet.{u} d.p := by
    rw [← projectiveKanQuillenModelCategory_fibrations]
    exact d.hp
  refine ⟨_, a, b, fac, trivialCofibrations_app_of_projectiveFibrations_llp ha, fun k ↦ ?_⟩
  rw [fibration_iff, projectiveKanQuillenModelCategory_fibrations]
  intro l
  change fibrations SSet.{u} (d.p.app (k, l) ≫ 𝟙 _)
  simpa only [Category.comp_id] using hp (k, l)

/-- A weak comparison from pointwise cofibrant values to pointwise fibrant
values in the projective Kan–Quillen diagram model has a strict bifibrant
factor whose comparison to the target is pointwise trivial. -/
theorem exists_bifibrantCover_of_projectiveKanQuillen
    {X Y : I ⥤ J ⥤ SSet.{u}} (η : X ⟶ Y)
    (hX : ∀ k, IsCofibrant (X.obj k)) (hY : ∀ k, IsFibrant (Y.obj k))
    (hη : ∀ k, WeakEquivalence (η.app k)) :
    ∃ (Q : I ⥤ J ⥤ SSet.{u}) (a : X ⟶ Q) (b : Q ⟶ Y), a ≫ b = η ∧
      ∀ k, (IsCofibrant (Q.obj k) ∧ IsFibrant (Q.obj k)) ∧
        trivialCofibrations (J ⥤ SSet.{u}) (a.app k) ∧
        trivialFibrations (J ⥤ SSet.{u}) (b.app k) := by
  obtain ⟨Q, a, b, fac, ha, hb⟩ :=
    exists_pointwiseTrivialCofibration_fibration_of_projectiveKanQuillen η
  refine ⟨Q, a, b, fac, fun k ↦ ?_⟩
  let _ : IsCofibrant (X.obj k) := hX k
  let _ : IsFibrant (Y.obj k) := hY k
  let _ : Cofibration (a.app k) := ((mem_trivialCofibrations_iff _).1 (ha k)).1
  let _ : Fibration (b.app k) := hb k
  have hw : weakEquivalences (J ⥤ SSet.{u}) (b.app k) := by
    apply (weakEquivalences (J ⥤ SSet.{u})).of_precomp _ _ (ha k).2
    rw [← NatTrans.comp_app, fac]
    exact (weakEquivalence_iff _).1 (hη k)
  exact ⟨⟨isCofibrant_of_cofibration (a.app k), isFibrant_of_fibration (b.app k)⟩,
    ha k, ⟨mem_fibrations _, hw⟩⟩

end

end HigherToposTheory
