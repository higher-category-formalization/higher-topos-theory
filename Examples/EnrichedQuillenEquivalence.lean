module

import HigherToposTheory.Chapter1.EnrichedQuillenEquivalence

open CategoryTheory CategoryTheory.MonoidalCategory HomotopicalAlgebra

namespace HigherToposTheory

set_option backward.isDefEq.respectTransparency false

universe u v u' v'

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {C : Type u'} [Category.{v'} C] [EnrichedOrdinaryCategory V C]

private def enrichedIdentityIso :
    𝟭 C ≅ enrichedUnderlying (EnrichedFunctor.id V C) :=
  NatIso.ofComponents (fun X ↦ Iso.refl X) (by
    intro X Y f
    change f ≫ 𝟙 Y = 𝟙 X ≫ (eHomEquiv V).symm (eHomEquiv V f ≫ 𝟙 _)
    simp)

private def enrichedIdentityAdjunction :
    𝟭 C ⊣ enrichedUnderlying (EnrichedFunctor.id V C) :=
  (Adjunction.id (C := C)).ofNatIsoRight enrichedIdentityIso

private theorem identityHomEquiv {X Y : C} (f : X ⟶ Y) :
    ((enrichedIdentityAdjunction (V := V) (C := C)).homEquiv X Y) f = f := by
  change (((Adjunction.id (C := C)).ofNatIsoRight enrichedIdentityIso).homEquiv X Y) f = f
  rw [Adjunction.homEquiv_ofNatIsoRight_apply]
  change ((Adjunction.id (C := C)).homEquiv X Y) f ≫ 𝟙 Y = f
  have h : ((Adjunction.id (C := C)).homEquiv X Y) f = f := by
    rw [Adjunction.homEquiv_unit]
    exact Category.id_comp f
  exact (Category.comp_id _).trans h

private theorem identityUnit (X : C) :
    (enrichedIdentityAdjunction (V := V) (C := C)).unit.app X = 𝟙 X :=
  ((enrichedIdentityAdjunction (V := V) (C := C)).homEquiv_id X).symm.trans
    (identityHomEquiv (V := V) (𝟙 X))

variable [ModelCategory V] [ModelCategory C]

-- The comparison of the identity adjunction is the actual identity tensor map.
example (M : EnrichedModelTensors V C) (X : C) (S : V) :
    enrichedTensorMate M enrichedIdentityAdjunction M X S = 𝟙 _ := by
  let adj := enrichedIdentityAdjunction (V := V) (C := C)
  let Y := (M.tensor.obj S).obj X
  have h : enrichedAdjunctionHom adj X Y = 𝟙 (X ⟶[V] Y) := by
    change (𝟙 (X ⟶[V] Y)) ≫ eHomWhiskerRight V (adj.unit.app X) Y = 𝟙 _
    have hu : adj.unit.app X = 𝟙 X := identityUnit X
    rw [hu]
    simp
  have e := enrichedTensorMate_comp_homEquiv M adj M X Y S (𝟙 Y)
  change ((M.tensorHom X).homEquiv S Y)
      (adj.homEquiv Y Y (enrichedTensorMate M adj M X S ≫ 𝟙 Y)) =
    ((M.tensorHom X).homEquiv S Y) (𝟙 Y) ≫ enrichedAdjunctionHom adj X Y at e
  rw [h] at e
  have e' := ((M.tensorHom X).homEquiv S Y).injective (e.trans (Category.comp_id _))
  let b : Y ⟶ Y := enrichedTensorMate M adj M X S
  exact (Category.comp_id b).symm.trans ((identityHomEquiv (V := V) (b ≫ 𝟙 Y)).symm.trans e')

end HigherToposTheory
