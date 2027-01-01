import HigherToposTheory.Chapter1.SliceNerve

/-! The ordinary overcategory property on probes with parallel endomorphisms,
nonconstant legs and the empty probe. -/

open CategoryTheory HigherToposTheory
open scoped CategoryTheory.Join

namespace OrdinaryOvercategoryTests

noncomputable section

def timesBool : Type ⥤ Type where
  obj A := A × Bool
  map f := ↾fun p => (f p.1, p.2)

def diagram (u : Bool → Bool) : Type ⥤ Over Bool :=
  Over.lift timesBool { app := fun _ => ↾fun p => u p.2, naturality := by intros; rfl }

abbrev point : Fin 1 ⥤ Type := (Functor.const _).obj Bool

def extension (u : Bool → Bool) :=
  ordinaryOvercategoryHomEquiv Type point (diagram u)

example (u : Bool → Bool) :
    Join.inclRight Type (Fin 1) ⋙ (extension u).val = point := (extension u).property

example (u : Bool → Bool) :
    Join.inclLeft Type (Fin 1) ⋙ (extension u).val = timesBool :=
  ordinaryOvercategoryHomEquiv_inclLeft point (diagram u)

example :
    (Join.inclLeft Type (Fin 1) ⋙ (extension id).val).map (↾Bool.not) ≠
    (Join.inclLeft Type (Fin 1) ⋙ (extension id).val).map (𝟙 Bool) := by
  unfold extension
  erw [ordinaryOvercategoryHomEquiv_inclLeft point (diagram id)]
  intro e
  have h : (true, false) = (false, false) := congrArg (fun g => g (false, false)) e
  contradiction

example :
    (extension id).val.map (Join.edge Bool (0 : Fin 1)) ≫
        eqToHom (CategoryTheory.Functor.congr_obj (extension id).property 0) =
      eqToHom (CategoryTheory.Functor.congr_obj
        (ordinaryOvercategoryHomEquiv_inclLeft point (diagram id)) Bool) ≫
        (↾Prod.snd : Bool × Bool ⟶ Bool) :=
  ordinaryOvercategoryHomEquiv_edge point (diagram id) Bool

example : extension id ≠ extension Bool.not := by
  intro h
  have e := (ordinaryOvercategoryHomEquiv Type point).injective h
  change diagram id = diagram Bool.not at e
  have a := CategoryTheory.Functor.congr_obj e PUnit
  have t : HEq ((diagram id).obj PUnit).hom ((diagram Bool.not).obj PUnit).hom :=
    by rw [a]
  have q : (↾fun p : PUnit × Bool => p.2) = (↾fun p : PUnit × Bool => !p.2) := eq_of_heq t
  have c : false = true := congrArg (fun g => g (PUnit.unit, false)) q
  contradiction

example : (ordinaryOvercategoryHomEquiv Type point (timesBool ⋙ diagram id)).val =
      Join.mapPair timesBool (𝟭 (Fin 1)) ⋙ (extension id).val :=
  ordinaryOvercategoryHomEquiv_naturality point timesBool (diagram id)

example : (ordinaryOvercategoryHomEquiv Type point).symm (extension id) = diagram id :=
  (ordinaryOvercategoryHomEquiv Type point).symm_apply_apply _

example (u : Bool → Bool) : ordinaryOvercategoryHomEquiv Type point
    ((ordinaryOvercategoryHomEquiv Type point).symm (extension u)) = extension u :=
  (ordinaryOvercategoryHomEquiv Type point).apply_symm_apply (extension u)

example (G : { F : Fin 0 ⋆ Fin 1 ⥤ Type //
    Join.inclRight (Fin 0) (Fin 1) ⋙ F = (Functor.const (Fin 1)).obj Bool }) :
    ordinaryOvercategoryAtHomEquiv (Fin 0) Bool
      ((ordinaryOvercategoryAtHomEquiv (Fin 0) Bool).symm G) = G :=
  (ordinaryOvercategoryAtHomEquiv (Fin 0) Bool).apply_symm_apply G

end

end OrdinaryOvercategoryTests
