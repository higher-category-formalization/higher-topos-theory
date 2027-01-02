module

import HigherToposTheory.Chapter5.FiniteProductEnvelopeSubcategory

open CategoryTheory CategoryTheory.Limits HigherToposTheory

namespace FiniteProductUniqueMoving

noncomputable section

private abbrev C := Type 0
private abbrev F := 𝟭 C

-- These are the actual three changed comparisons, not stand-alone products.
private abbrev extensionIso :=
  (FiniteProductEnvelope.counitIso.{0} C C).app F

private abbrev retractionIso :=
  FiniteProductEnvelopeSubcategory.thetaCompPhiPlusIso.{0} C

private abbrev restrictionIso :=
  (FiniteProductEnvelopeSubcategory.thetaRestrictCompEIso.{0} C C).app F

private abbrev singleton := (FiniteProductEnvelope.theta.{0} C).obj (Bool : Type)

-- The original exposed forward maps are exactly the designated projections.
example :
    extensionIso.hom.app Bool =
      FiniteProductEnvelope.productProjection F singleton PUnit.unit := rfl

example :
    retractionIso.hom.app Bool = Pi.π singleton.component PUnit.unit := rfl

example :
    restrictionIso.hom.app Bool =
      FiniteProductEnvelopeSubcategory.ePlusProjection F singleton PUnit.unit := rfl

-- The original inverse is the actual lift of the identity on each singleton.
-- Check it using the universal property, not an assumed transparency change.
example :
    extensionIso.inv.app Bool =
      Pi.lift (f := fun i : singleton.Index ↦ F.obj (singleton.component i))
        (fun _ : PUnit ↦ 𝟙 (Bool : Type)) := by
  apply Pi.hom_ext
  intro i
  cases i
  have h1 : extensionIso.inv.app Bool ≫ extensionIso.hom.app Bool =
      𝟙 (Bool : Type) := (extensionIso.app Bool).inv_hom_id
  have h2 := Pi.lift_comp_π (f := fun i : singleton.Index ↦ F.obj (singleton.component i)) (P := (Bool : Type))
    (fun _ : PUnit ↦ 𝟙 (Bool : Type)) PUnit.unit
  exact h1.trans h2.symm

example :
    retractionIso.inv.app Bool =
      Pi.lift (f := singleton.component) (fun _ : PUnit ↦ 𝟙 (Bool : Type)) := by
  apply Pi.hom_ext
  intro i
  cases i
  have h1 : retractionIso.inv.app Bool ≫ retractionIso.hom.app Bool =
      𝟙 (Bool : Type) := (retractionIso.app Bool).inv_hom_id
  have h2 := Pi.lift_comp_π (f := singleton.component) (P := (Bool : Type))
    (fun _ : PUnit ↦ 𝟙 (Bool : Type)) PUnit.unit
  exact h1.trans h2.symm

example :
    restrictionIso.inv.app Bool =
      Pi.lift (f := ((FiniteProductEnvelopeSubcategory.mapEnvelopePlus.{0} F).obj
        singleton).component) (fun _ : PUnit ↦ 𝟙 (Bool : Type)) := by
  apply Pi.hom_ext
  intro i
  cases i
  have h1 : restrictionIso.inv.app Bool ≫ restrictionIso.hom.app Bool =
      𝟙 (Bool : Type) := (restrictionIso.app Bool).inv_hom_id
  have h2 := Pi.lift_comp_π (f := ((FiniteProductEnvelopeSubcategory.mapEnvelopePlus.{0} F).obj
        singleton).component) (P := (Bool : Type))
    (fun _ : PUnit ↦ 𝟙 (Bool : Type)) PUnit.unit
  exact h1.trans h2.symm

-- Preimage a concrete element by the changed iso, move along the actual
-- image of a nonidentity arrow under the actual composite functor, then
-- evaluate the changed forward iso. This tests the full natural map.
private def flip : (Bool : Type) ⟶ Bool := ↾fun b ↦ !b

private def moved {K : C ⥤ C} (e : K ≅ 𝟭 C) (f : (Bool : Type) ⟶ Bool)
    (b : Bool) : Bool :=
  e.hom.app Bool (K.map f (e.inv.app Bool b))

private theorem moved_eq {K : C ⥤ C} (e : K ≅ 𝟭 C) (f : (Bool : Type) ⟶ Bool)
    (b : Bool) : moved e f b = f b := by
  have h : e.inv.app Bool ≫ K.map f ≫ e.hom.app Bool = f := calc
    _ = e.inv.app Bool ≫ (e.hom.app Bool ≫ f) :=
      congrArg (e.inv.app Bool ≫ ·) (e.hom.naturality f)
    _ = f := (e.app Bool).inv_hom_id_assoc f
  exact congrArg (fun g : (Bool : Type) ⟶ Bool ↦ g b) h

-- The same input true moves to false under flip, but stays true under identity.
-- Test both directions of flip on all three actual singleton comparisons.
example :
    moved extensionIso flip true = false ∧
    moved extensionIso flip false = true ∧
    moved extensionIso (𝟙 Bool) true = true :=
  ⟨moved_eq _ _ _, moved_eq _ _ _, moved_eq _ _ _⟩

example :
    moved retractionIso flip true = false ∧
    moved retractionIso flip false = true ∧
    moved retractionIso (𝟙 Bool) true = true :=
  ⟨moved_eq _ _ _, moved_eq _ _ _, moved_eq _ _ _⟩

example :
    moved restrictionIso flip true = false ∧
    moved restrictionIso flip false = true ∧
    moved restrictionIso (𝟙 Bool) true = true :=
  ⟨moved_eq _ _ _, moved_eq _ _ _, moved_eq _ _ _⟩

end

end FiniteProductUniqueMoving
