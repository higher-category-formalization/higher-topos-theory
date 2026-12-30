module

public import Examples.StrictChunkIncoming
public import Examples.StrictChunkObstruction
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.EqToHom

/-!
# The padded factorization of an incoming arrow (Hub #3400)

We use the folk criteria explicitly: injective on objects in the ambient left class,
and surjective on objects and fully faithful in the right class. In the projective case
we prove the lifting property for the left leg against **arbitrary** equivariant functors
in that right class. In particular we do not assume thinness of either category in the
test functor. Only the center of the incoming fan must be thin.

This is the ordinary categorical step of [HTT A.3.4.1(b)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=903),
not a construction of the simplicial model structure or the coherent nerve comparison.
-/

@[expose] public section

open CategoryTheory

namespace HigherToposTheory.Examples.UnequalComponents.Padding

noncomputable section

universe u v w v' w'

variable {R : Arities.{u}} {G : Type} {D E : Middle.{u}}

instance paddedCategory : Category.{u} (Obj R G D) where
  Hom := PaddedHom
  id _ := ⟨⟨rfl⟩⟩
  comp a b := ⟨thenArrow a.down b.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

instance paddedThin (x y : Obj R G D) : Subsingleton (x ⟶ y) :=
  inferInstanceAs (Subsingleton (PaddedHom x y))

def paddedIso {x y : Obj R G D} (a : PaddedHom x y) : x ≅ y where
  hom := a
  inv := ⟨⟨a.down.down.symm⟩⟩
  hom_inv_id := Subsingleton.elim _ _
  inv_hom_id := Subsingleton.elim _ _

instance paddedGroupoid : IsGroupoid (Obj R G D) := by
  constructor
  intro x y a
  exact ⟨⟨(paddedIso a).inv, (paddedIso a).hom_inv_id, (paddedIso a).inv_hom_id⟩⟩

def paddedMap (s : Square D E) (g : G → G) : Obj R G D ⥤ Obj R G E where
  obj := map s g
  map {i j} a := ⟨mapArrow s g (show PaddedHom i j from a).down⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

namespace Incoming

variable {X Y X' Y' X'' Y'' : Type u} (d : Data X Y) {e : Data X' Y'} {k : Data X'' Y''}

def rotate : Padded R d ⥤ Padded R d := paddedMap (rotation d) Bool.not

theorem rotate_sq : rotate (R := R) d ⋙ rotate d = 𝟭 _ :=
  CategoryTheory.Functor.ext (generator_sq (rotation_sq d)) (fun _ _ _ ↦ Subsingleton.elim _ _)

section Changes

variable {d}

def changeFunctor (s : Change d e) : Padded R d ⥤ Padded R e := paddedMap (induced s) id

theorem change_unit (d : Data X Y) : changeFunctor (R := R) (refl d) = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  change map (induced (refl d)) id x = x
  rw [induced_refl, map_id]

theorem change_comp (s : Change d e) (t : Change e k) :
    changeFunctor (R := R) s ⋙ changeFunctor t = changeFunctor (chain s t) := by
  refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  change map (induced t) id (map (induced s) id x) = map (induced (chain s t)) id x
  rw [map_comp, induced_chain]
  rfl

theorem change_equivariant (s : Change d e) :
    rotate (R := R) d ⋙ changeFunctor s = changeFunctor s ⋙ rotate e :=
  CategoryTheory.Functor.ext (equivariant _ (induced_equivariant s))
    (fun _ _ _ ↦ Subsingleton.elim _ _)

def changeIso {s t : Change d e} (h : ∀ y, e.p (s.target y) = e.p (t.target y)) :
    changeFunctor (R := R) s ≅ changeFunctor t :=
  NatIso.ofComponents (fun z ↦ paddedIso ⟨changeArrow (s := s) (t := t) h z⟩)
    (fun _ ↦ Subsingleton.elim _ _)

end Changes

section Projection

variable [Category.{w} Y] (hc : ∀ i j : Y, Nonempty (i ⟶ j) ↔ d.p i = d.p j)
variable [∀ i j : Y, Subsingleton (i ⟶ j)]

def projection : Padded R d ⥤ Y where
  obj := right d
  map {i j} a := rightHom d (fun x y : Y ↦ x ⟶ y) hc (i := i) (j := j) a
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

def projectionFF : (projection (R := R) d hc).FullyFaithful where
  preimage {i j} a := rightPreimage d (fun x y : Y ↦ x ⟶ y) hc (i := i) (j := j) a
  map_preimage {i j} a := right_section d (fun x y : Y ↦ x ⟶ y) hc (i := i) (j := j) a
  preimage_map {i j} a := right_retraction d (fun x y : Y ↦ x ⟶ y) hc (i := i) (j := j) a

theorem projection_equivariant (B : Y ⥤ Y) (hb : ∀ y, B.obj y = d.b y) :
    rotate (R := R) d ⋙ projection d hc = projection d hc ⋙ B :=
  CategoryTheory.Functor.ext (fun z ↦ (right_equivariant d z).trans (hb _).symm)
    (fun _ _ _ ↦ Subsingleton.elim _ _)

end Projection

section Legs

variable [Category.{v} X] [Category.{w} Y]

/-- Extract the data from the actual functors. For an ambient arrow use identity actions. -/
def fromFunctor (F : X ⥤ Y) (A : X ⥤ X) (B : Y ⥤ Y) (aa : A ⋙ A = 𝟭 X)
    (bb : B ⋙ B = 𝟭 Y) (comm : A ⋙ F = F ⋙ B) (p : Y → Bool)
    (hc : ∀ i j : Y, Nonempty (i ⟶ j) ↔ p i = p j) (hne : Unequal p) : Data X Y where
  f := F.obj
  p := p
  a := A.obj
  b := B.obj
  aa := CategoryTheory.Functor.congr_obj aa
  bb := CategoryTheory.Functor.congr_obj bb
  comm := CategoryTheory.Functor.congr_obj comm
  fixed := by
    refine involution_preserves_component hne (f := B.obj) ?_ (CategoryTheory.Functor.congr_obj bb)
    intro i j h
    obtain ⟨a⟩ := (hc i j).mpr h
    exact (hc _ _).mp ⟨B.map a⟩

variable (hc : ∀ i j : Y, Nonempty (i ⟶ j) ↔ d.p i = d.p j)
    (F : X ⥤ Y) (hf : ∀ x, F.obj x = d.f x)

def inclusion : X ⥤ Padded R d where
  obj := left d
  map {i j} a := leftHom (R := R) d (fun x y : Y ↦ x ⟶ y) hc (x := i) (y := j) (by
    rw [← hf i, ← hf j]
    exact F.map a)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

theorem inclusion_equivariant (A : X ⥤ X) (ha : ∀ x, A.obj x = d.a x) :
    A ⋙ inclusion (R := R) d hc F hf = inclusion d hc F hf ⋙ rotate d :=
  CategoryTheory.Functor.ext (fun x ↦ congrArg (left d) (ha x))
    (fun _ _ _ ↦ Subsingleton.elim _ _)

variable [∀ i j : Y, Subsingleton (i ⟶ j)]

theorem factorization :
    inclusion (R := R) d hc F hf ⋙ projection d hc = F ∧
    Function.Injective (inclusion (R := R) d hc F hf).obj ∧
    Function.Surjective (projection (R := R) d hc).obj ∧
    Nonempty (projection (R := R) d hc).FullyFaithful :=
  ⟨CategoryTheory.Functor.ext (fun x ↦ (hf x).symm) (fun _ _ _ ↦ Subsingleton.elim _ _),
    left_injective d, right_surjective d, ⟨projectionFF d hc⟩⟩

/-- Both leg equations are equalities of functors, not just after passing to
components or replacing the square by an isomorphic one. -/
theorem change_legs [Category.{v'} X'] [Category.{w'} Y'] [∀ i j : Y', Subsingleton (i ⟶ j)]
    (hc' : ∀ i j : Y', Nonempty (i ⟶ j) ↔ e.p i = e.p j)
    (F' : X' ⥤ Y') (hf' : ∀ x, F'.obj x = e.f x) (s : Change d e)
    (S : X ⥤ X') (T : Y ⥤ Y') (hs : ∀ x, S.obj x = s.source x) (ht : ∀ y, T.obj y = s.target y) :
    inclusion (R := R) d hc F hf ⋙ changeFunctor s = S ⋙ inclusion e hc' F' hf' ∧
    projection (R := R) d hc ⋙ T = changeFunctor s ⋙ projection e hc' := by
  constructor
  · exact CategoryTheory.Functor.ext (fun x ↦ (left_natural (R := R) s x).trans
      (congrArg (left e) (hs x).symm)) (fun _ _ _ ↦ Subsingleton.elim _ _)
  · exact CategoryTheory.Functor.ext (fun z ↦ (ht _).trans (right_natural s z))
      (fun _ _ _ ↦ Subsingleton.elim _ _)

end Legs

section Lifting

variable {K L : Type u} [Category.{v'} K] [Category.{w'} L]

/-- The two triangles after projection determine a lift on arrows, even if the test
categories are not thin. The equalities on objects are essential here. -/
theorem cancel_on_arrows {Z : Type u} [Category.{v} Z] (Q : K ⥤ L) [Q.Faithful]
    {S T : Z ⥤ K} (obj : ∀ z, S.obj z = T.obj z) (h : S ⋙ Q = T ⋙ Q) : S = T := by
  refine CategoryTheory.Functor.hext obj (fun i j f ↦ ?_)
  have hm : HEq ((S ⋙ Q).map f) ((T ⋙ Q).map f) := by rw [h]
  exact reflect_hom (fun i j : K ↦ i ⟶ j) (fun i j : L ↦ i ⟶ j) Q.obj Q.map
    (fun _ _ ↦ Q.map_injective) (obj i) (obj j) (S.map f) (T.map f) hm

variable [Category.{v} X] [Category.{w} Y]

/-- Projective cofibration criterion for the actual padded left leg. `C` and `M` are
the test actions. We only need the involution equation for `C`. -/
theorem projective_lift (hc : ∀ i j : Y, Nonempty (i ⟶ j) ↔ d.p i = d.p j)
    (F : X ⥤ Y) (hf : ∀ x, F.obj x = d.f x) (A : X ⥤ X) (ha : ∀ x, A.obj x = d.a x)
    (C : K ⥤ K) (cc : C ⋙ C = 𝟭 K) (M : L ⥤ L)
    (Q : K ⥤ L) [Q.Full] [Q.Faithful] (surj : Function.Surjective Q.obj) (eq : C ⋙ Q = Q ⋙ M)
    (U : X ⥤ K) (V : Padded R d ⥤ L) (hu : A ⋙ U = U ⋙ C) (hv : rotate d ⋙ V = V ⋙ M)
    (sq : U ⋙ Q = inclusion d hc F hf ⋙ V) :
    ∃ T : Padded R d ⥤ K, inclusion d hc F hf ⋙ T = U ∧ T ⋙ Q = V ∧ rotate d ⋙ T = T ⋙ C := by
  have hu' (x : X) : U.obj (d.a x) = C.obj (U.obj x) :=
    (congrArg U.obj (ha x).symm).trans (CategoryTheory.Functor.congr_obj hu x)
  obtain ⟨l, hl, hq, he⟩ := lift_objects d C.obj (CategoryTheory.Functor.congr_obj cc) M.obj
    Q.obj surj (CategoryTheory.Functor.congr_obj eq) U.obj V.obj hu'
    (CategoryTheory.Functor.congr_obj hv) (CategoryTheory.Functor.congr_obj sq)
  obtain ⟨lm, hm⟩ := lift_homs (fun i j : Padded R d ↦ i ⟶ j)
    (fun i j : K ↦ i ⟶ j) (fun i j : L ↦ i ⟶ j) Q.obj Q.map
    (fun _ _ ↦ Q.map_surjective) V.obj V.map l hq
  let T := CategoryTheory.Functor.Faithful.div V Q l hq (@lm) (fun {i j f} ↦ hm i j f)
  have tq : T ⋙ Q = V :=
    CategoryTheory.Functor.Faithful.div_comp V Q l hq (@lm) (fun {i j f} ↦ hm i j f)
  refine ⟨T, cancel_on_arrows Q (S := inclusion d hc F hf ⋙ T) (T := U) hl ?_, tq,
    cancel_on_arrows Q (S := rotate d ⋙ T) (T := T ⋙ C) he ?_⟩
  · change inclusion d hc F hf ⋙ T ⋙ Q = U ⋙ Q
    rw [tq, sq]
  · change rotate d ⋙ T ⋙ Q = T ⋙ C ⋙ Q
    rw [tq, eq]
    change rotate d ⋙ V = (T ⋙ Q) ⋙ M
    rw [tq, hv]

end Lifting

section Moving

open W

example : fromFunctor moving moving moving moving_sq moving_sq rfl
    component moving_homs unequal = movingData := rfl

example : inclusion (R := finiteArities) movingData moving_homs moving (fun _ ↦ rfl) ⋙
      changeFunctor movingChange =
    moving ⋙ inclusion movingData moving_homs moving (fun _ ↦ rfl) :=
  (change_legs (R := finiteArities) movingData moving_homs moving (fun _ ↦ rfl)
    moving_homs moving (fun _ ↦ rfl) movingChange moving moving (fun _ ↦ rfl) (fun _ ↦ rfl)).1

example : (changeFunctor movingChange).obj movingCopy ≠ movingCopy ∧
    Nonempty (changeFunctor (R := finiteArities) movingChange ≅ 𝟭 _) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have e := (right_natural movingChange movingCopy).trans (congrArg (right movingData) h)
    exact (show pair false ≠ pair true by intro h; cases h) e
  · have i := changeIso (R := finiteArities) (s := movingChange) (t := refl movingData)
      component_move
    rw [change_unit] at i
    exact ⟨i⟩

/-- Test the projective lift against the right factor of the same moving example.
The triangle over W forces every such diagonal to move a padded copy. -/
example : ∃ T : Padded finiteArities movingData ⥤ Padded finiteArities movingData,
    rotate movingData ⋙ T = T ⋙ rotate movingData ∧
    T.obj ((rotate movingData).obj movingCopy) ≠ T.obj movingCopy := by
  let I := inclusion (R := finiteArities) movingData moving_homs moving (fun _ ↦ rfl)
  let Q := projection (R := finiteArities) movingData moving_homs
  obtain ⟨_, _, hs, ⟨ff⟩⟩ := factorization (R := finiteArities) movingData moving_homs moving
    (fun _ ↦ rfl)
  let : Q.Full := ff.full
  let : Q.Faithful := ff.faithful
  have eq : rotate movingData ⋙ Q = Q ⋙ moving :=
    projection_equivariant movingData moving_homs moving (fun _ ↦ rfl)
  obtain ⟨T, _, hq, he⟩ := projective_lift movingData moving_homs moving (fun _ ↦ rfl)
    moving (fun _ ↦ rfl) (rotate movingData) (rotate_sq movingData) moving Q hs eq I Q
    (inclusion_equivariant movingData moving_homs moving (fun _ ↦ rfl) moving (fun _ ↦ rfl)) eq rfl
  refine ⟨T, he, fun h ↦ ?_⟩
  have h' (z) : Q.obj (T.obj z) = Q.obj z := CategoryTheory.Functor.congr_obj hq z
  have e := congrArg Q.obj h
  rw [h', h'] at e
  have f := (CategoryTheory.Functor.congr_obj eq movingCopy).symm.trans e
  exact (show pair false ≠ pair true by intro h; cases h) f

end Moving

end Incoming

end

end HigherToposTheory.Examples.UnequalComponents.Padding
