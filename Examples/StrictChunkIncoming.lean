module

public import Examples.StrictChunkPadding

/-!
# The incoming map in the unequal-component example (Hub #3400)

For [HTT A.3.4.1(b)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=903), take `X`
to be the objects of the coproduct and `Y` those of the thin center. No freeness is
required on `X`: the lift there is prescribed. Both the new raw objects and all extra
copies have free orbits. We use two raw copies even on forgetting the action; this
still gives an object injection followed by a fully faithful surjection.
-/

@[expose] public section

namespace HigherToposTheory.Examples.UnequalComponents.Padding

noncomputable section

universe u v w r

/-- Raise the thin hom to the same universe as the objects, so the middle is small
in the same sense as its inputs. -/
abbrev PaddedHom {R : Arities.{u}} {G : Type} {D : Middle.{u}} (i j : Obj R G D) :=
  ULift.{u} (Arrow i j)

namespace Incoming

open Obj

variable {X Y X' Y' X'' Y'' : Type u} {R : Arities.{u}}

/-- Object data of an equivariant arrow. Strict involutions of the center preserve
its colors by `involution_preserves_component`. -/
structure Data (X Y : Type u) where
  f : X → Y
  p : Y → Bool
  a : X → X
  b : Y → Y
  aa : ∀ x, a (a x) = x
  bb : ∀ y, b (b y) = y
  comm : ∀ x, f (a x) = b (f x)
  fixed : ∀ y, p (b y) = p y

variable (d : Data X Y)

def raw : X ⊕ (Bool × Y) → Y
  | .inl x => d.f x
  | .inr (false, y) => y
  | .inr (true, y) => d.b y

def middle : Middle.{u} := ⟨X ⊕ (Bool × Y), Y, d.p ∘ raw d, d.p⟩

def turn : X ⊕ (Bool × Y) → X ⊕ (Bool × Y) := Sum.map d.a (fun z ↦ (!z.1, z.2))

theorem raw_turn (z) : raw d (turn d z) = d.b (raw d z) := by
  rcases z with x | ⟨(_ | _), y⟩
  · exact d.comm _
  · rfl
  · exact (d.bb _).symm

def rotation : Square (middle d) (middle d) where
  raw := turn d
  center := d.b
  colors := id
  raw_eq z := (congrArg d.p (raw_turn d z)).trans (d.fixed _)
  center_eq := d.fixed

theorem rotation_sq : comp (rotation d) (rotation d) = identity (middle d) := by
  refine Square.ext (funext ?_) (funext d.bb) rfl
  rintro (x | ⟨(_ | _), y⟩)
  · exact congrArg Sum.inl (d.aa x)
  · rfl
  · rfl

abbrev Padded (R : Arities.{u}) (d : Data X Y) := Obj R Bool (middle d)

def left (x : X) : Padded R d := old (.inl x)

def right (z : Padded R d) : Y := raw d (original z)

theorem factor (x : X) : right d (left (R := R) d x) = d.f x := rfl

theorem left_injective : Function.Injective (left (R := R) d) :=
  fun _ _ h ↦ Sum.inl.inj (congrArg original h)

theorem right_surjective : Function.Surjective (right (R := R) d) :=
  fun y ↦ ⟨old (.inr (false, y)), rfl⟩

theorem right_equivariant (z : Padded R d) :
    right d (generator (rotation d) z) = d.b (right d z) :=
  (congrArg (raw d) (original_map _ _ z)).trans (raw_turn d _)

theorem in_chunk (surj : Function.Surjective d.p) {large : Bool}
    (gap : Gap R (middle d) (!large) large) :
    Function.Surjective (color (R := R) (D := middle d) (G := Bool)) ∧
    Unequal (color (R := R) (D := middle d) (G := Bool)) := by
  have hp : Function.Surjective (middle d).p := by
    intro c
    obtain ⟨y, hy⟩ := surj c
    exact ⟨.inr (false, y), hy⟩
  obtain ⟨z, hz⟩ := hp large
  exact ⟨color_surjective hp, padded_unequal gap false z hz⟩

/-- On a commutative square, the new coordinate is unchanged, *not* translated. -/
structure Change {X Y X' Y' : Type u} (d : Data X Y) (e : Data X' Y') where
  source : X → X'
  target : Y → Y'
  colors : Bool → Bool
  square : ∀ x, target (d.f x) = e.f (source x)
  onSource : ∀ x, source (d.a x) = e.a (source x)
  onTarget : ∀ y, target (d.b y) = e.b (target y)
  onColor : ∀ y, e.p (target y) = colors (d.p y)

variable {d} {e : Data X' Y'} {k : Data X'' Y''}

/-- The component function is determined, not extra structure on a map of fans.
The last premise follows by mapping an arrow between the two objects. -/
def makeChange (surj : Function.Surjective d.p) (a : X → X') (b : Y → Y')
    (sq : ∀ x, b (d.f x) = e.f (a x)) (ha : ∀ x, a (d.a x) = e.a (a x))
    (hb : ∀ y, b (d.b y) = e.b (b y))
    (pres : ∀ i j, d.p i = d.p j → e.p (b i) = e.p (b j)) : Change d e where
  source := a
  target := b
  colors c := e.p (b (Classical.choose (surj c)))
  square := sq
  onSource := ha
  onTarget := hb
  onColor y := pres _ _ (Classical.choose_spec (surj (d.p y))).symm

theorem Change.ext (surj : Function.Surjective d.p) {s t : Change d e}
    (ha : s.source = t.source) (hb : s.target = t.target) : s = t := by
  have h : s.colors = t.colors := by
    funext c
    obtain ⟨y, rfl⟩ := surj c
    rw [← s.onColor, ← t.onColor, hb]
  cases s; cases t; cases ha; cases hb; cases h; rfl

def changeRaw (s : Change d e) := Sum.map s.source (fun z : Bool × Y ↦ (z.1, s.target z.2))

theorem raw_natural (s : Change d e) (z) : s.target (raw d z) = raw e (changeRaw s z) := by
  rcases z with x | ⟨(_ | _), y⟩
  · exact s.square _
  · rfl
  · exact s.onTarget _

def induced (s : Change d e) : Square (middle d) (middle e) where
  raw := changeRaw s
  center := s.target
  colors := s.colors
  raw_eq z := (congrArg e.p (raw_natural s z).symm).trans (s.onColor _)
  center_eq := s.onColor

theorem induced_equivariant (s : Change d e) :
    comp (rotation d) (induced s) = comp (induced s) (rotation e) := by
  refine Square.ext (funext ?_) (funext s.onTarget) rfl
  rintro (x | z)
  · exact congrArg Sum.inl (s.onSource x)
  · rfl

theorem left_natural (s : Change d e) (x : X) :
    map (induced s) id (left (R := R) d x) = left e (s.source x) := rfl

theorem right_natural (s : Change d e) (z : Padded R d) :
    s.target (right d z) = right e (map (induced s) id z) := by
  unfold right
  rw [original_map]
  exact raw_natural s _

def refl (d : Data X Y) : Change d d :=
  ⟨id, id, id, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

def chain (s : Change d e) (t : Change e k) : Change d k where
  source := t.source ∘ s.source
  target := t.target ∘ s.target
  colors := t.colors ∘ s.colors
  square x := (congrArg t.target (s.square x)).trans (t.square _)
  onSource x := (congrArg t.source (s.onSource x)).trans (t.onSource _)
  onTarget y := (congrArg t.target (s.onTarget y)).trans (t.onTarget _)
  onColor y := (t.onColor _).trans (congrArg t.colors (s.onColor y))

theorem induced_refl (d : Data X Y) : induced (refl d) = identity _ := by
  refine Square.ext (funext ?_) rfl rfl
  rintro (x | z) <;> rfl

theorem induced_chain (s : Change d e) (t : Change e k) :
    comp (induced s) (induced t) = induced (chain s t) := by
  refine Square.ext (funext ?_) rfl rfl
  rintro (x | z) <;> rfl

/-- A transformation on target maps suffices on the incoming middle. -/
def changeArrow {s t : Change d e} (h : ∀ y, e.p (s.target y) = e.p (t.target y))
    (z : Padded R d) : Arrow (map (induced s) id z) (map (induced t) id z) :=
  liftIso (f := induced s) (g := induced t) (fun x ↦
    (congrArg e.p (raw_natural s x).symm).trans
      ((h _).trans (congrArg e.p (raw_natural t x)))) id id z

variable (d) {K L : Type u}

/-- The full relative object lift. No fixed-point surjectivity is used or needed. -/
theorem lift_objects (c : K → K) (cc : ∀ x, c (c x) = x) (m : L → L)
    (q : K → L) (surj : Function.Surjective q) (eq : ∀ x, q (c x) = m (q x))
    (u : X → K) (v : Padded R d → L) (hu : ∀ x, u (d.a x) = c (u x))
    (hv : ∀ z, v (generator (rotation d) z) = m (v z)) (sq : ∀ x, q (u x) = v (left d x)) :
    ∃ l : Padded R d → K, (∀ x, l (left d x) = u x) ∧ (∀ z, q (l z) = v z) ∧
      ∀ z, l (generator (rotation d) z) = c (l z) := by
  obtain ⟨pick, hp⟩ := Classical.axiomOfChoice surj
  let base : (middle d).Z → K
    | .inl x => u x
    | .inr (false, y) => pick (v (old (.inr (false, y))))
    | .inr (true, y) => c (pick (v (old (.inr (false, y)))))
  have comm : ∀ z, base ((rotation d).raw z) = c (base z) := by
    rintro (x | ⟨(_ | _), y⟩)
    · exact hu _
    · rfl
    · exact (cc _).symm
  have ok : ∀ z, q (base z) = v (old z) := by
    rintro (x | ⟨(_ | _), y⟩)
    · exact sq _
    · exact hp _
    · exact (eq _).trans ((congrArg m (hp _)).trans (hv (old (.inr (false, y)))).symm)
  obtain ⟨l, hl, hq, he⟩ := extend_choices (rotation_sq d) c cc (fun z w ↦ q w = v z)
    (fun z w h ↦ (eq w).trans ((congrArg m h).trans (hv z).symm)) base comm ok (fun _ ↦ surj _)
  exact ⟨l, fun x ↦ hl (.inl x), hq, he⟩

section Hom

variable (N : Y → Y → Type w) (hc : ∀ i j, Nonempty (N i j) ↔ d.p i = d.p j)

/-- The left leg sends a morphism to the unique arrow between the two old objects. -/
def leftHom {x y : X} (f : N (d.f x) (d.f y)) : PaddedHom (left (R := R) d x) (left d y) :=
  ⟨⟨(hc _ _).mp ⟨f⟩⟩⟩

def rightHom {i j : Padded R d} (a : PaddedHom i j) : N (right d i) (right d j) :=
  Classical.choice ((hc _ _).mpr a.down.down)

def rightPreimage {i j : Padded R d} (a : N (right d i) (right d j)) : PaddedHom i j :=
  ⟨⟨(hc _ _).mp ⟨a⟩⟩⟩

theorem right_section [∀ i j, Subsingleton (N i j)] {i j : Padded R d}
    (a : N (right d i) (right d j)) :
    rightHom d N hc (rightPreimage d N hc a) = a := Subsingleton.elim _ _

theorem right_retraction {i j : Padded R d} (a : PaddedHom i j) :
    rightPreimage d N hc (i := i) (j := j) (rightHom d N hc a) = a := Subsingleton.elim _ _

theorem factor_hom [∀ i j, Subsingleton (N i j)] {x y : X} (f : N (d.f x) (d.f y)) :
    rightHom d N hc (leftHom (R := R) d N hc (x := x) (y := y) f) = f := Subsingleton.elim _ _

end Hom

section Lift

/-- Lift the maps of *all* hom sets along a full functor with a specified object lift.
Heterogeneous equality is needed because the object triangle is only propositionally
commutative. This is the arrow input for Mathlib's `Functor.Faithful.div`. -/
theorem lift_homs {Z : Type u} (H : Z → Z → Type r) (M : K → K → Type v) (N : L → L → Type w)
    (q : K → L) (qm : ∀ {a b}, M a b → N (q a) (q b))
    (full : ∀ a b, Function.Surjective (@qm a b)) (v : Z → L)
    (vm : ∀ {i j}, H i j → N (v i) (v j)) (l : Z → K) (hl : ∀ z, q (l z) = v z) :
    ∃ lm : ∀ {i j}, H i j → M (l i) (l j), ∀ i j (f : H i j), HEq (qm (lm f)) (vm f) := by
  have lift (a b : K) (x y : L) (ha : q a = x) (hb : q b = y) (f : N x y) :
      ∃ g : M a b, HEq (qm g) f := by
    subst x y
    obtain ⟨g, hg⟩ := full a b f
    exact ⟨g, heq_of_eq hg⟩
  exact ⟨fun {i j} f ↦ Classical.choose (lift _ _ _ _ (hl i) (hl j) (vm f)),
    fun i j f ↦ Classical.choose_spec (lift _ _ _ _ (hl i) (hl j) (vm f))⟩

/-- With the same object data, faithfulness detects strict equality on arrows.
Used both for the prescribed restriction and for strict equivariance of the lift. -/
theorem reflect_hom (M : K → K → Type v) (N : L → L → Type w)
    (q : K → L) (qm : ∀ {a b}, M a b → N (q a) (q b))
    (faithful : ∀ a b, Function.Injective (@qm a b)) {a b a' b'}
    (ha : a = a') (hb : b = b') (f : M a b) (g : M a' b') (h : HEq (qm f) (qm g)) : HEq f g := by
  subst a' b'
  exact heq_of_eq (faithful _ _ (eq_of_heq h))

end Lift

section Moving

open W

/-- One incoming arrow, with both source and target moving. -/
def movingData : Data W W := ⟨move, component, move, move, move_sq, move_sq,
  fun _ ↦ rfl, component_move⟩

def movingGap : Gap finiteArities (middle movingData) false true := by
  refine finiteGap true
    [.inl (.inl single), .inl (.inl (pair false)), .inl (.inl (pair true)),
     .inl (.inr (false, single)), .inl (.inr (false, pair false)), .inl (.inr (false, pair true)),
     .inl (.inr (true, single)), .inl (.inr (true, pair false)), .inl (.inr (true, pair true)),
     .inr single, .inr (pair false), .inr (pair true)] ?_ ?_
    [pair false, pair true] [single] ?_ ?_ ?_ (by decide)
  · simp [middle, List.nodup_cons]
  · rintro (((_ | (_ | _)) | ⟨(_ | _), (_ | (_ | _))⟩) | (_ | (_ | _))) <;> simp
  · simp [middle, List.nodup_cons]
  · intro x hx
    cases x with
    | single => cases hx with | tail _ h => cases h with | tail _ k => cases k
    | pair => rfl
  · rintro (_ | i) h
    · exact List.mem_cons_self
    · cases h

def movingCopy : Padded finiteArities movingData :=
  (realize movingGap false (.inl (pair false)) rfl (blank _ _ _)).val

theorem moving_chunk :
    Function.Surjective (color (D := middle movingData) (R := finiteArities) (G := Bool)) ∧
    Unequal (color (D := middle movingData) (R := finiteArities) (G := Bool)) :=
  in_chunk movingData (fun b ↦ ⟨rep b, component_rep b⟩) (large := true) movingGap

/-- The projection out of the raw middle itself is the test surjection. In particular
the prescribed lift on the old summand must not be replaced by a free copy. -/
example : ∃ l : Padded finiteArities movingData → W ⊕ (Bool × W),
    (∀ x, l (left movingData x) = .inl x) ∧
    (∀ z, raw movingData (l z) = right movingData z) ∧
    l (generator (rotation movingData) movingCopy) ≠ l movingCopy := by
  obtain ⟨l, h, hq, _⟩ := lift_objects movingData (turn movingData)
    (congrFun (congrArg Square.raw (rotation_sq movingData)))
    move (raw movingData) (fun y ↦ ⟨.inr (false, y), rfl⟩) (raw_turn movingData)
    Sum.inl (right (R := finiteArities) movingData) (fun _ ↦ rfl) (right_equivariant _) (fun _ ↦ rfl)
  refine ⟨l, h, hq, fun e ↦ ?_⟩
  have eq := congrArg (raw movingData) e
  rw [hq, hq, right_equivariant] at eq
  exact (show pair false ≠ pair true by intro h; cases h) eq

def movingChange : Change movingData movingData :=
  makeChange (fun b ↦ ⟨rep b, component_rep b⟩) move move (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun i j h ↦ (component_move i).trans (h.trans (component_move j).symm))

example (z : Padded finiteArities movingData) :
    map (induced movingChange) id (map (induced movingChange) id z) = z ∧
    map (induced movingChange) id (generator (rotation movingData) z) =
      generator (rotation movingData) (map (induced movingChange) id z) ∧
    map (induced movingChange) id (left (R := finiteArities) movingData (pair false)) =
      left movingData (pair true) := by
  have h : chain movingChange movingChange = refl movingData :=
    Change.ext (fun b ↦ ⟨rep b, component_rep b⟩) (funext move_sq) (funext move_sq)
  refine ⟨?_, equivariant _ (induced_equivariant movingChange) _, left_natural movingChange _⟩
  rw [map_comp, induced_chain, h, induced_refl]
  exact map_id _

example : right movingData (map (induced movingChange) id movingCopy) = pair false ∧
    Nonempty (Arrow (map (induced movingChange) id movingCopy) movingCopy) := by
  refine ⟨(right_natural movingChange movingCopy).symm, ?_⟩
  have h := changeArrow (s := movingChange) (t := refl movingData) component_move movingCopy
  rw [induced_refl, map_id] at h
  exact ⟨h⟩

/-- Test the arrow lift and its uniqueness on the moving generator, with the padded
projection itself as the fully faithful functor. -/
example : ∃ lm : ∀ {i j : Padded finiteArities movingData}, Arrow i j →
      Arrow (generator (rotation movingData) i) (generator (rotation movingData) j),
    ∀ i j (f : Arrow i j), lm f = mapArrow (rotation movingData) Bool.not f := by
  let q := right (R := finiteArities) movingData
  let qm : ∀ {i j}, Arrow i j → WArrow (q i) (q j) := fun a ↦ a
  obtain ⟨lm, hm⟩ := lift_homs Arrow Arrow WArrow q qm (fun _ _ a ↦ ⟨a, rfl⟩)
    (move ∘ q) (fun f ↦ moveMap (qm f)) (generator (rotation movingData)) (right_equivariant _)
  refine ⟨@lm, fun i j f ↦ ?_⟩
  have he (x y x' y' : W) (hx : x = x') (hy : y = y') (a : WArrow x y) (b : WArrow x' y') :
      HEq a b := by subst x' y'; exact heq_of_eq (Subsingleton.elim _ _)
  exact eq_of_heq (reflect_hom Arrow WArrow q qm (fun _ _ _ _ h ↦ h) rfl rfl (lm f)
    (mapArrow (rotation movingData) Bool.not f) ((hm i j f).trans
      (he _ _ _ _ (right_equivariant movingData i).symm (right_equivariant movingData j).symm _ _)))

theorem moving_homs (x y : W) : Nonempty (WArrow x y) ↔ component x = component y :=
  ⟨fun ⟨a⟩ ↦ a.down, fun h ↦ ⟨⟨h⟩⟩⟩

example (f : WArrow (pair true) (pair false)) :
    rightHom movingData WArrow moving_homs
      (leftHom (R := finiteArities) movingData WArrow moving_homs
        (x := pair false) (y := pair true) f) = f ∧
    ∃ a : PaddedHom movingCopy (left (R := finiteArities) movingData (pair true)),
      rightHom movingData WArrow moving_homs a = f ∧
      rightPreimage movingData WArrow moving_homs (i := movingCopy)
        (j := left (R := finiteArities) movingData (pair true))
        (rightHom movingData WArrow moving_homs a) = a := by
  let z := left (R := finiteArities) movingData (pair true)
  exact ⟨factor_hom (x := pair false) (y := pair true) _ _ _ _,
    rightPreimage movingData WArrow moving_homs (i := movingCopy) (j := z) f,
    right_section movingData WArrow moving_homs (i := movingCopy) (j := z) f,
    right_retraction movingData WArrow moving_homs _⟩

end Moving

end Incoming

end

end HigherToposTheory.Examples.UnequalComponents.Padding
