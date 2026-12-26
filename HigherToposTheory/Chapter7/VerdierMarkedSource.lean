module

public import HigherToposTheory.Chapter7.HypercoverIndex
public import HigherToposTheory.Chapter7.VerdierSphereClasses

/-!
# The strict marked source of the Verdier comparison

Objects are acyclic marks of actual hypercovers over the chosen stage.
Strict triangles preserve the prescribed point literally, so they act on the
original pointed sphere classes. The coefficient replacement postcomposes
the same original representatives (DHI, Theorem 8.6(c)).
-/

@[expose] public section

open CategoryTheory Opposite SSet

set_option backward.isDefEq.respectTransparency false

namespace HigherToposTheory.VerdierClasses

open HypercoverIndex StrictLocalLifting

universe u

noncomputable section

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  {A : ObjectClass J X} {V : Index A}

/-- A mark is a strict local acyclic fibration to the chosen stage. -/
def acyclicMark (V : Index A) : ObjectProperty (Over V) :=
  fun a => StrictLocalAcyclic J a.hom.hom.left

/-- The strict slice restricted to acyclic marks. -/
abbrev Marked (V : Index A) := (acyclicMark V).FullSubcategory

/-- Regard an actual acyclic refinement as a strict mark. -/
abbrev marked {a : Index A} (q : a ⟶ V) (hq : StrictLocalAcyclic J q.hom.left) :
    Marked V := ⟨Over.mk q, hq⟩

/-- The actual marked arrow to the chosen stage. -/
abbrev mark (a : Marked V) : a.obj.left ⟶ V := a.obj.hom

variable {F G : Cᵒᵖ ⥤ SSet.{u}} {n : ℕ} {v : V.obj.left ⟶ F} {a b c : Marked V}

private abbrev castSphere {P : Cᵒᵖ ⥤ SSet.{u}} {q q' : P ⟶ V.obj.left} (h : q = q') :
    SphereMaps n q v → SphereMaps n q' v := fun x => h ▸ x

private theorem castSphere_val {P : Cᵒᵖ ⥤ SSet.{u}} {q q' : P ⟶ V.obj.left} (h : q = q')
    (x : SphereMaps n q v) : (castSphere h x).val = x.val := by
  cases h
  rfl

private theorem castSphere_rel {P : Cᵒᵖ ⥤ SSet.{u}} {q q' : P ⟶ V.obj.left} (h : q = q')
    {x y : SphereMaps n q v} (e : SphereRel x y) :
    SphereRel (castSphere h x) (castSphere h y) := by
  cases h
  exact e

/-- Strict precomposition along a triangle whose prescribed points agree literally. -/
def markedPullback (f : a ⟶ b) (x : SphereMaps n (mark b).hom.left v) :
    SphereMaps n (mark a).hom.left v :=
  (congrArg (fun q : a.obj.left ⟶ V => q.hom.left) (Over.w f.hom)) ▸
    precompSphere f.hom.left.hom.left x

theorem markedPullback_val (f : a ⟶ b) (x : SphereMaps n (mark b).hom.left v) :
    (markedPullback f x).val =
      presheafTensorMapLeft f.hom.left.hom.left (QuotientSphere n) ≫ x.val :=
  castSphere_val _ _

/-- Strict pullback preserves the original fixed-side cylinder. -/
theorem markedPullback_rel (f : a ⟶ b) {x y : SphereMaps n (mark b).hom.left v}
    (h : SphereRel x y) : SphereRel (markedPullback f x) (markedPullback f y) :=
  castSphere_rel _ (precompSphere_rel f.hom.left.hom.left h)

private theorem markedPullback_id (x : SphereMaps n (mark a).hom.left v) :
    markedPullback (𝟙 a) x = x := by
  apply Subtype.ext
  rw [markedPullback_val]
  apply NatTrans.ext
  funext T
  ext m z
  rfl

private theorem markedPullback_comp (f : a ⟶ b) (g : b ⟶ c)
    (x : SphereMaps n (mark c).hom.left v) :
    markedPullback (f ≫ g) x = markedPullback f (markedPullback g x) := by
  apply Subtype.ext
  rw [markedPullback_val, markedPullback_val, markedPullback_val]
  apply NatTrans.ext
  funext T
  ext m z
  rfl

/-- The source diagram consists of the original relative homotopy classes at the
literal pullback point of each acyclic mark. -/
def markedSource (V : Index A) (n : ℕ) (v : V.obj.left ⟶ F) :
    (Marked V)ᵒᵖ ⥤ Type u where
  obj a := SphereClasses n (mark a.unop).hom.left v
  map f := ↾(Quot.lift (fun x => Quot.mk _ (markedPullback f.unop x))
    (fun _ _ h => Quot.sound (markedPullback_rel f.unop h)))
  map_id a := by
    apply ConcreteCategory.hom_ext
    intro x
    induction x using Quot.ind with
    | _ x =>
      exact congrArg (Quot.mk _) (markedPullback_id x)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    induction x using Quot.ind with
    | _ x =>
      exact congrArg (Quot.mk _) (markedPullback_comp g.unop f.unop x)

/-- The stage transition is represented by the given original strict arrow. -/
theorem markedSource_map_mk (f : a ⟶ b) (x : SphereMaps n (mark b).hom.left v) :
    (markedSource V n v).map f.op (Quot.mk _ x) = Quot.mk _ (markedPullback f x) :=
  rfl

/-- Postcompose the original representatives by the actual coefficient map. -/
def markedReplacement (η : F ⟶ G) :
    markedSource V n v ⟶ markedSource V n (v ≫ η) where
  app a := ↾(Quot.lift (fun f => Quot.mk _ (postSphere f η))
    (fun _ _ h => Quot.sound (postSphere_rel η h)))
  naturality {a b} f := by
    apply ConcreteCategory.hom_ext
    intro x
    induction x using Quot.ind with
    | _ x =>
      apply congrArg (Quot.mk _)
      apply Subtype.ext
      change (markedPullback f.unop x).val ≫ η =
        (markedPullback f.unop (postSphere x η)).val
      rw [markedPullback_val, markedPullback_val, Category.assoc]
      rfl

/-- The replacement acts by postcomposition on every original sphere. -/
theorem markedReplacement_app_mk (η : F ⟶ G) (a : Marked V)
    (x : SphereMaps n (mark a).hom.left v) :
    (markedReplacement η).app (op a) (Quot.mk _ x) = Quot.mk _ (postSphere x η) :=
  rfl

end

end HigherToposTheory.VerdierClasses
