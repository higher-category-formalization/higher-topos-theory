module

public import HigherToposTheory.Chapter2.HomotopyExtensionLifting
public import HigherToposTheory.Chapter2.SimplicialFactorizations

import Mathlib.CategoryTheory.LiftingProperties.PushoutProduct
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!

# Pushout-products of left anodyne maps

HTT Corollary 2.1.2.7 says that a simplicial pushout-product of a left
anodyne map and a monomorphism is left anodyne. Corollary 2.1.2.9 gives
the associated pullback-hom lifting properties.

We use the initial-endpoint pushout-product characterization of left
fibrations and the associativity and symmetry of pushout-products.

-/

public section

open CategoryTheory MonoidalCategory Opposite SSet

universe u

namespace HigherToposTheory

private theorem mono_pushoutProduct {A B C D : SSet.{u}} (f : A ⟶ B) (g : C ⟶ D)
    [Mono f] [Mono g] : Mono (Arrow.mk f □ Arrow.mk g).hom := by
  let F := Subcomplex.range f
  let G := Subcomplex.range g
  let ef : Arrow.mk f ≅ Arrow.mk F.ι :=
    Arrow.isoMk (asIso (Subcomplex.toRange f)) (Iso.refl _) (by simp [F])
  let eg : Arrow.mk g ≅ Arrow.mk G.ι :=
    Arrow.isoMk (asIso (Subcomplex.toRange g)) (Iso.refl _) (by simp [G])
  let e : Arrow.mk (Arrow.mk f □ Arrow.mk g).hom ≅ Arrow.mk (F.unionProd G).ι :=
    (Arrow.pushoutProduct.mapIso ef).app (Arrow.mk g) ≪≫
      (Arrow.pushoutProduct.obj (Arrow.mk F.ι)).mapIso eg ≪≫
        (Subcomplex.unionProd.ιIso F G).symm
  exact ((MorphismProperty.monomorphisms SSet.{u}).arrow_mk_iso_iff e).2 inferInstance

/-- The canonical pullback-hom along a monomorphism preserves left fibrations
(HTT Corollary 2.1.2.9). -/
theorem isLeftFibration_pullbackHom {A B X S : SSet.{u}} (i : A ⟶ B) [Mono i]
    (p : X ⟶ S) (hp : IsLeftFibration p) :
    IsLeftFibration ((op (Arrow.mk i)) ⋔ Arrow.mk p).hom := by
  apply (isLeftFibration_iff_initialEndpoint_pushoutProduct _).2
  intro U V k hk
  let a := Arrow.mk k
  let b := Arrow.mk i
  let e := Arrow.mk initialEndpoint.{u}.ι
  apply (Arrow.PushoutProduct.hasLiftingProperty_iff'
    (X := a □ e) (Y := b) (Z := Arrow.mk p)).1
  let comparison : ((a □ e) □ b) ≅ ((a □ b) □ e) :=
    Arrow.PushoutProduct.associator a e b ≪≫
      (Arrow.pushoutProduct.obj a).mapIso (Arrow.PushoutProduct.braiding e b) ≪≫
        (Arrow.PushoutProduct.associator a b e).symm
  have : Mono (a □ b).hom := mono_pushoutProduct k i
  exact (HasLiftingProperty.iff_of_arrow_iso_left comparison p).2
    ((isLeftFibration_iff_initialEndpoint_pushoutProduct p).1 hp (a □ b).hom)

/-- The pushout-product of a left anodyne map and a monomorphism is
left anodyne (HTT Corollary 2.1.2.7). -/
theorem isLeftAnodyne_pushoutProduct {A B C D : SSet.{u}} {i : A ⟶ B}
    (hi : IsLeftAnodyne i) (j : C ⟶ D) [Mono j] : IsLeftAnodyne (Arrow.mk i □ Arrow.mk j).hom := by
  intro X S p hp
  exact Arrow.PushoutProduct.hasLiftingProperty_mk_iff'.2
    (hi _ (isLeftFibration_pullbackHom j p hp))

/-- The canonical pullback-hom of a left anodyne map and a left fibration
is a trivial Kan fibration (HTT Corollary 2.1.2.9). -/
theorem trivialKanFibrations_pullbackHom {A B X S : SSet.{u}} {i : A ⟶ B}
    (hi : IsLeftAnodyne i) (p : X ⟶ S) (hp : IsLeftFibration p) :
    trivialKanFibrations ((op (Arrow.mk i)) ⋔ Arrow.mk p).hom := by
  change SSet.modelCategoryQuillen.I.rlp _
  rw [← SSet.rlp_monomorphisms]
  intro C D j hj
  exact Arrow.PushoutProduct.hasLiftingProperty_mk_iff.1
    (isLeftAnodyne_pushoutProduct hi j p hp)

end HigherToposTheory
