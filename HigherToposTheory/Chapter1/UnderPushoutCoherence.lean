module

public import Mathlib.CategoryTheory.Comma.Over.Pullback

/-!
# Coherence for changes of root by pushout

In the limit step of HTT A.1.5.11 (April 2017, printed p. 807), each earlier
cell-tree diagram is pushed to the root at a common upper stage. To compare two
such diagrams, the successive changes of root must agree with the direct change
on the original objects and on the new root. These equations use Mathlib's
adjunction comparisons and make the comparison for three root maps associative.
-/

public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

namespace HigherToposTheory.UnderPushoutCoherence

universe v u

variable {C : Type u} [Category.{v} C] {W X Y Z : C}

attribute [local instance] hasPushout_of_right_iso

/-- The identity change of root takes the original-object leg to the identity. -/
@[reassoc (attr := simp)]
theorem inl_pushoutId (A : Under X) :
    pushout.inl A.hom (𝟙 X) ≫ ((Under.pushoutId (X := X)).hom.app A).right =
      𝟙 A.right := by
  have unit_eq := congrArg (fun k => k.right)
    (unit_conjugateEquiv_symm (Adjunction.id (C := Under X))
      (Under.mapPushoutAdj (𝟙 X)) (Under.mapId X).inv A)
  simp only [Adjunction.id_unit, NatTrans.id_app, Category.id_comp, Under.mapId_inv_app_right,
    Under.mapPushoutAdj_unit_app] at unit_eq
  exact unit_eq.symm

/-- The identity change of root takes the new-root leg to the original structure map. -/
@[reassoc (attr := simp)]
theorem inr_pushoutId (A : Under X) :
    pushout.inr A.hom (𝟙 X) ≫ ((Under.pushoutId (X := X)).hom.app A).right = A.hom :=
  Under.w ((Under.pushoutId (X := X)).hom.app A)

private theorem mapComp_inv_right (f : W ⟶ X) (g : X ⟶ Y) (A : Under Y) :
    ((Under.mapComp f g).inv.app A).right = 𝟙 A.right := by
  rw [Under.mapComp, eqToIso.inv, eqToHom_app, Under.eqToHom_right]
  rfl

/-- The adjunction comparison takes the original-object leg to the two successive
original-object legs. -/
@[reassoc (attr := simp)]
theorem inl_pushoutComp (f : W ⟶ X) (g : X ⟶ Y) [HasPushoutsAlong f] [HasPushoutsAlong g]
    (A : Under W) :
    pushout.inl A.hom (f ≫ g) ≫ ((Under.pushoutComp f g).hom.app A).right =
      pushout.inl A.hom f ≫ pushout.inl (pushout.inr A.hom f) g := by
  have unit_eq := congrArg (fun k => k.right)
    (unit_conjugateEquiv_symm ((Under.mapPushoutAdj f).comp (Under.mapPushoutAdj g))
      (Under.mapPushoutAdj (f ≫ g)) (Under.mapComp f g).inv A)
  simp only [Under.comp_right, Adjunction.comp_unit_app, Under.mapPushoutAdj_unit_app,
    mapComp_inv_right] at unit_eq
  change (pushout.inl A.hom f ≫ pushout.inl (pushout.inr A.hom f) g) ≫ 𝟙 _ =
    pushout.inl A.hom (f ≫ g) ≫ ((Under.pushoutComp f g).hom.app A).right at unit_eq
  exact unit_eq.symm.trans (Category.comp_id _)

/-- The adjunction comparison takes the new-root leg to the final root leg. -/
@[reassoc (attr := simp)]
theorem inr_pushoutComp (f : W ⟶ X) (g : X ⟶ Y) [HasPushoutsAlong f] [HasPushoutsAlong g]
    (A : Under W) :
    pushout.inr A.hom (f ≫ g) ≫ ((Under.pushoutComp f g).hom.app A).right =
      pushout.inr (pushout.inr A.hom f) g :=
  Under.w ((Under.pushoutComp f g).hom.app A)

/-- Transport of change of root along an equality of root maps. -/
noncomputable def pushoutCongr {f g : W ⟶ X} [HasPushoutsAlong f] [HasPushoutsAlong g] (e : f = g) :
    Under.pushout f ≅ Under.pushout g := by
  subst g
  exact Iso.refl _

/-- Transport of the root map preserves the original-object leg. -/
@[reassoc (attr := simp)]
theorem inl_pushoutCongr {f g : W ⟶ X} [HasPushoutsAlong f] [HasPushoutsAlong g] (e : f = g)
    (A : Under W) :
    pushout.inl A.hom f ≫ ((pushoutCongr e).hom.app A).right = pushout.inl A.hom g := by
  subst g
  exact Category.comp_id _

set_option backward.isDefEq.respectTransparency false in
private theorem inl_pushout_map (f : W ⟶ X) [HasPushoutsAlong f] {A B : Under W} (k : A ⟶ B) :
    pushout.inl A.hom f ≫ ((Under.pushout f).map k).right =
      k.right ≫ pushout.inl B.hom f := by
  simp only [Under.pushout_map, Under.homMk_right, pushout.inl_desc]

set_option backward.isDefEq.respectTransparency false in
/-- For three root maps the two comparisons with the iterated pushout agree, using
transport along associativity on root maps and the associator on functors. -/
theorem pushoutComp_assoc (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z)
    [HasPushoutsAlong f] [HasPushoutsAlong g] [HasPushoutsAlong h] :
    Under.pushoutComp (f ≫ g) h ≪≫ isoWhiskerRight (Under.pushoutComp f g) (Under.pushout h) ≪≫
        (Under.pushout f).associator (Under.pushout g) (Under.pushout h) =
      pushoutCongr (Category.assoc f g h) ≪≫ Under.pushoutComp f (g ≫ h) ≪≫
        isoWhiskerLeft (Under.pushout f) (Under.pushoutComp g h) := by
  apply Iso.ext
  apply NatTrans.ext
  funext A
  apply Under.UnderMorphism.ext
  apply pushout.hom_ext (f := A.hom) (g := (f ≫ g) ≫ h)
  · simp only [Iso.trans_hom, NatTrans.comp_app, Under.comp_right, isoWhiskerRight_hom,
      isoWhiskerLeft_hom, whiskerRight_app, whiskerLeft_app, Functor.associator_hom_app,
      Category.comp_id]
    erw [← Category.assoc, inl_pushoutComp (f ≫ g) h A, Category.assoc,
      inl_pushout_map h ((Under.pushoutComp f g).hom.app A),
      ← Category.assoc, inl_pushoutComp f g A, Category.assoc]
    erw [← Category.assoc _ ((pushoutCongr (Category.assoc f g h)).hom.app A).right,
      inl_pushoutCongr (Category.assoc f g h) A,
      ← Category.assoc _ ((Under.pushoutComp f (g ≫ h)).hom.app A).right,
      inl_pushoutComp f (g ≫ h) A, Category.assoc,
      inl_pushoutComp g h ((Under.pushout f).obj A)]
    rfl
  · change ((Under.pushout ((f ≫ g) ≫ h)).obj A).hom ≫ _ =
      ((Under.pushout ((f ≫ g) ≫ h)).obj A).hom ≫ _
    exact (Under.w _).trans (Under.w _).symm

end HigherToposTheory.UnderPushoutCoherence
