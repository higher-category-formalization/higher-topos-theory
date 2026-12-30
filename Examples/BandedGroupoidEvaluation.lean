module

import HigherToposTheory.Chapter7.BandedGroupoidEvaluation
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# Moving-target and non-example witnesses for `BandedGroupoidEvaluation`

This file checks `HigherToposTheory.Chapter7.BandedGroupoidEvaluation` on non-skeletal targets and
non-identity bands:

1. `Moving`: For any abelian group `A`, the two-object connected groupoid `Two A` has two distinct
   objects `false ≠ true`, arbitrary arrows `arrow A a : false ⟶ true` between them, and a
   coherent `A`-band `band A`. We verify that evaluation on the identity-band subgroupoid recovers
   every arrow definitionally, distinct arrows lift to distinct natural transformations, and when
   `[Nontrivial A]` there is no natural transformation between an identity-band section at `false`
   and a trivial-degree section at `true`.
2. Concrete finite witnesses over `Multiplicative (ZMod 3)`: distinct objects and arrows, plus a
   non-identity automorphism degree (inversion `a ↦ a⁻¹`) that admits no natural transformation to
   the identity-band degree.
3. Non-examples showing necessity of coherence (`transport`) and commutativity: twisting the band
   identification at `true` by inversion on `Two (Multiplicative (ZMod 3))` violates `transport`,
   and the tautological identification on `SingleObj (Equiv.Perm (Fin 3))` violates central
   transport.
-/

open CategoryTheory HigherToposTheory.BandedGroupoidEvaluation

namespace HigherToposTheory.Examples.BandedGroupoidEvaluation

universe u

namespace Moving

variable (A : Type u) [CommGroup A]

/-- A non-skeletal connected groupoid equivalent to `SingleObj A`, with two distinct objects
`false` and `true`. -/
abbrev Two := InducedCategory (SingleObj A) (fun _ : Bool => SingleObj.star A)

noncomputable local instance groupoidTwo : Groupoid (Two A) where
  inv f := InducedCategory.homMk (inv f.hom)
  inv_comp f := InducedCategory.hom_ext (IsIso.inv_hom_id f.hom)
  comp_inv f := InducedCategory.hom_ext (IsIso.hom_inv_id f.hom)

/-- The coherent `A`-band on `Two A`. -/
def band : Band A (Two A) where
  atObj _ := {
    toFun := fun a => End.of (InducedCategory.homMk a)
    invFun := fun g => g.asHom.hom
    left_inv _ := rfl
    right_inv _ := rfl
    map_mul' _ _ := rfl }
  transport f a := InducedCategory.hom_ext (mul_comm f.hom a)

/-- The first object of `Two A`. -/
def left : Two A := false

/-- The second object of `Two A`. -/
def right : Two A := true

/-- The morphism from `left A` to `right A` indexed by `a : A`. -/
def arrow (a : A) : left A ⟶ right A := InducedCategory.homMk a

example (a : A) :
    (eval (band A) (MonoidHom.id A)).map
      ((lift (band A) (MonoidHom.id A)).map (arrow A a)) = arrow A a :=
  rfl

example : left A ≠ right A := Bool.false_ne_true

example {a c : A} (h : a ≠ c) :
    (lift (band A) (MonoidHom.id A)).map (arrow A a) ≠
      (lift (band A) (MonoidHom.id A)).map (arrow A c) := fun e =>
  h (congrArg (fun f => ((eval (band A) (MonoidHom.id A)).map f).hom) e)

example [Nontrivial A] :
    ¬ Nonempty
      (sectionAt (band A) (MonoidHom.id A) false ⟶ sectionAt (band A) 1 true) := by
  rintro ⟨η⟩
  have h := degree_eq (band A) η
  rw [degree_section, degree_section] at h
  obtain ⟨a, ha⟩ := exists_ne (1 : A)
  exact ha (DFunLike.congr_fun h a)

/-- The inversion automorphism `a ↦ a⁻¹` on a commutative group `A`. -/
def invHom : A →* A where
  toFun a := a⁻¹
  map_one' := inv_one
  map_mul' a b := mul_inv a b

/-- The cyclic group `ZMod 3` written multiplicatively, used for concrete finite witnesses below. -/
abbrev Z3 := Multiplicative (ZMod 3)

/-- Concrete finite witness with `A = Multiplicative (ZMod 3)`: distinct arrows lift to distinct
natural transformations. -/
example :
    (liftId (band Z3)).map (arrow Z3 (Multiplicative.ofAdd 1)) ≠
      (liftId (band Z3)).map (arrow Z3 (Multiplicative.ofAdd 2)) := by
  intro e
  have h := congrArg (fun f => ((evalId (band Z3)).map f).hom) e
  change (Multiplicative.ofAdd (1 : ZMod 3)) = Multiplicative.ofAdd (2 : ZMod 3) at h
  exact absurd h (by decide)

/-- Concrete finite witness with `A = Multiplicative (ZMod 3)`: there is no natural transformation
between the identity-band section at `false` and the non-identity inversion-band section at
`true`. -/
example :
    ¬ Nonempty (sectionAt (band Z3) (MonoidHom.id Z3) false ⟶
      sectionAt (band Z3) (invHom Z3) true) := by
  rintro ⟨η⟩
  have h := degree_eq (band Z3) η
  rw [degree_section, degree_section] at h
  have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd 1)
  exact absurd h1 (by decide)

/-- Non-example 1: twisting the identification `Z3 ≃* End true` by inversion while leaving
`End false` untwisted violates the transport law along `arrow Z3 0 : false ⟶ true`. -/
example :
    let atObj : ∀ y : Two Z3, Z3 ≃* End y := fun
      | false => (band Z3).atObj false
      | true => (MulEquiv.inv Z3).trans ((band Z3).atObj true)
    ¬ (∀ {y z : Two Z3} (f : y ⟶ z) (a : Z3),
        ((atObj y) a).asHom ≫ f = f ≫ ((atObj z) a).asHom) := by
  intro atObj h
  have h1 := congrArg (fun m => (m.hom : Z3))
    (h (arrow Z3 (Multiplicative.ofAdd 0)) (Multiplicative.ofAdd 1))
  dsimp [atObj, left, right, arrow, band] at h1
  change (Multiplicative.ofAdd (0 : ZMod 3)) * Multiplicative.ofAdd (1 : ZMod 3) =
      (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ * Multiplicative.ofAdd (0 : ZMod 3) at h1
  exact absurd h1 (by decide)

end Moving

/-- Non-example 2: for the non-abelian group `S₃ = Equiv.Perm (Fin 3)`, the tautological
identification `S₃ ≃* End (SingleObj.star S₃)` fails the central transport condition. -/
example :
    ¬ (∀ (f a : Equiv.Perm (Fin 3)),
      ((SingleObj.toEnd (Equiv.Perm (Fin 3)) a).asHom ≫
        (f : SingleObj.star (Equiv.Perm (Fin 3)) ⟶ SingleObj.star (Equiv.Perm (Fin 3)))) =
      ((f : SingleObj.star (Equiv.Perm (Fin 3)) ⟶ SingleObj.star (Equiv.Perm (Fin 3))) ≫
        (SingleObj.toEnd (Equiv.Perm (Fin 3)) a).asHom)) := by
  intro h
  have h1 := h (Equiv.swap 0 1) (Equiv.swap 1 2)
  change (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) =
      Equiv.swap 1 2 * Equiv.swap 0 1 at h1
  exact absurd h1 (by decide)

end HigherToposTheory.Examples.BandedGroupoidEvaluation
