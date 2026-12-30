module

/-!
# The component obstruction to strictification

Finite part of [Hub #3400](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3400),
concerning [HTT 4.2.4.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=276)
and [A.3.4.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=908).

For an arbitrary two-component groupoid presented by a component label `p`, a strict
involution induces mutually inverse functions between the two fibers if it moves even one
label. This uses equality on objects, not just isomorphism. We then give the objects,
homs and maps for the three-object example. We use `Bool` with XOR for C₂.
-/

@[expose] public section

namespace HigherToposTheory.Examples.UnequalComponents

universe u

/-- The two fibers of the component map have unequal cardinalities. -/
def Unequal {X : Type u} (p : X → Bool) : Prop :=
  ¬ ∃ (f : {x // p x = false} → {x // p x = true})
      (g : {x // p x = true} → {x // p x = false}),
    Function.LeftInverse g f ∧ Function.LeftInverse f g

/-- A strictly invertible map preserving and reflecting connectedness cannot permute
unequal components. There is no finiteness requirement on either fiber. -/
theorem preserves_component {X : Type u} {p : X → Bool} (hne : Unequal p)
    {f g : X → X} (hgf : Function.LeftInverse g f) (hfg : Function.LeftInverse f g)
    (hf : ∀ x y, p (f x) = p (f y) ↔ p x = p y) (x : X) : p (f x) = p x := by
  apply Bool.not_eq_not.mp
  intro hx
  have swap (y : X) : p (f y) = !p y := by
    by_cases hy : p y = p x
    · exact ((hf y x).mpr hy).trans (hx.trans (congrArg Bool.not hy.symm))
    · have h := Bool.eq_not_of_ne (fun e ↦ hy ((hf y x).mp e))
      rw [h, hx, Bool.eq_not_of_ne hy]
  have back (y : X) : p (g y) = !p y := by
    have h := swap (g y)
    rw [hfg y] at h
    rw [h, Bool.not_not]
  apply hne
  refine ⟨fun y ↦ ⟨f y.val, by rw [swap, y.property]; rfl⟩,
    fun y ↦ ⟨g y.val, by rw [back, y.property]; rfl⟩, ?_, ?_⟩
  · exact fun y ↦ Subtype.ext (hgf y.val)
  · exact fun y ↦ Subtype.ext (hfg y.val)

/-- Reflection of connectedness follows by applying the strict generator twice. -/
theorem involution_preserves_component {X : Type u} {p : X → Bool} (hne : Unequal p)
    {f : X → X} (map : ∀ x y, p x = p y → p (f x) = p (f y)) (sq : ∀ x, f (f x) = x)
    (x : X) : p (f x) = p x := by
  refine preserves_component hne (f := f) (g := f) sq sq (fun a b ↦ ⟨?_, map a b⟩) x
  intro h
  have e := map (f a) (f b) h
  rwa [sq, sq] at e

/-- The object set of W. The isolated object and the pair represent the two components. -/
inductive W where
  | single
  | pair (i : Bool)

open W

def component : W → Bool
  | single => false
  | pair _ => true

def rep : Bool → W
  | false => single
  | true => pair false

theorem component_rep (b : Bool) : component (rep b) = b := by cases b <;> rfl

theorem unequal : Unequal component := by
  rintro ⟨_, g, _, hg⟩
  have only (x : {x // component x = false}) : x.val = single := by
    obtain ⟨(_ | i), h⟩ := x
    · rfl
    · cases h
  let a : {x // component x = true} := ⟨pair false, rfl⟩
  let b : {x // component x = true} := ⟨pair true, rfl⟩
  have e : a = b := hg.injective (Subtype.ext ((only (g a)).trans (only (g b)).symm))
  have : pair false = pair true := congrArg Subtype.val e
  cases this

/-- Exactly one arrow between any two objects of the same component, none otherwise. -/
abbrev WArrow (x y : W) := PLift (component x = component y)

def compose {x y z : W} (a : WArrow x y) (b : WArrow y z) : WArrow x z :=
  ⟨a.down.trans b.down⟩

def reverse {x y : W} (a : WArrow x y) : WArrow y x := ⟨a.down.symm⟩

theorem compose_reverse {x y : W} (a : WArrow x y) : compose a (reverse a) = ⟨rfl⟩ := rfl

theorem reverse_compose {x y : W} (a : WArrow x y) : compose (reverse a) a = ⟨rfl⟩ := rfl

/-- The induced function on components, computed on chosen representatives. -/
def onComponents (f : W → W) (b : Bool) := component (f (rep b))

theorem onComponents_component {f : W → W} (map : ∀ {x y}, WArrow x y → WArrow (f x) (f y))
    (x : W) : onComponents f (component x) = component (f x) :=
  (map (x := rep (component x)) (y := x) ⟨component_rep _⟩).down

/-- Componentwise criterion for the existence of a natural isomorphism. In a thin
groupoid, naturality and invertibility are automatic for such a family of arrows. -/
theorem same_components_iff {f g : W → W}
    (fm : ∀ {x y}, WArrow x y → WArrow (f x) (f y))
    (gm : ∀ {x y}, WArrow x y → WArrow (g x) (g y)) :
    onComponents f = onComponents g ↔ Nonempty (∀ x, WArrow (f x) (g x)) := by
  constructor
  · intro h
    refine ⟨fun x ↦ ⟨?_⟩⟩
    rw [← onComponents_component fm x, ← onComponents_component gm x, h]
  · rintro ⟨a⟩
    exact funext fun b ↦ (a (rep b)).down

/-- Strict C₂-action, specified by the generator and its action on arrows. -/
theorem strict_trivial {f : W → W} (map : ∀ {x y}, WArrow x y → WArrow (f x) (f y))
    (sq : ∀ x, f (f x) = x) (b : Bool) : onComponents f b = b := by
  exact (involution_preserves_component unequal (f := f)
    (fun x y h ↦ (map (x := x) (y := y) ⟨h⟩).down) sq (rep b)).trans (component_rep b)

/-- A genuine strict action, moving both objects of the larger component. -/
def move : W → W
  | single => single
  | pair i => pair (!i)

theorem component_move (x : W) : component (move x) = component x := by cases x <;> rfl

def moveMap {x y : W} (a : WArrow x y) : WArrow (move x) (move y) :=
  ⟨(component_move x).trans (a.down.trans (component_move y).symm)⟩

theorem move_sq (x : W) : move (move x) = x := by
  cases x with
  | single => rfl
  | pair i => exact congrArg pair (Bool.not_not i)

/-- Lift *every* component function to an endofunctor on objects. -/
def lift (s : Bool → Bool) (x : W) := rep (s (component x))

def liftMap (s : Bool → Bool) {x y : W} (a : WArrow x y) : WArrow (lift s x) (lift s y) :=
  ⟨congrArg (component ∘ rep ∘ s) a.down⟩

theorem onComponents_lift (s : Bool → Bool) (b : Bool) : onComponents (lift s) b = s b := by
  unfold onComponents lift
  rw [component_rep, component_rep]

/-- The coherent generator. Its square is isomorphic, but not equal, to the identity. -/
def swap := lift Bool.not

/-- The normalized weak action is literally the identity at the unit. -/
def act : Bool → W → W
  | false => id
  | true => swap

def actMap (g : Bool) {x y : W} (a : WArrow x y) : WArrow (act g x) (act g y) := by
  cases g
  · exact a
  · exact liftMap Bool.not a

theorem component_act (g : Bool) (x : W) : component (act g x) = (component x ^^ g) := by
  cases g
  · exact (Bool.xor_false _).symm
  · exact (component_rep _).trans (Bool.xor_true _).symm

/-- The compositor, in order of application of the two functors. -/
def multiply (g h : Bool) (x : W) : WArrow (act h (act g x)) (act (g ^^ h) x) := by
  refine ⟨?_⟩
  rw [component_act, component_act, component_act, Bool.xor_assoc]

theorem multiply_natural (g h : Bool) {x y : W} (a : WArrow x y) :
    compose (actMap h (actMap g a)) (multiply g h y) =
      compose (multiply g h x) (actMap (g ^^ h) a) := Subsingleton.elim _ _

def transport {x y : W} (e : x = y) : WArrow x y := ⟨congrArg component e⟩

theorem multiply_unit_left (g : Bool) (x : W) :
    multiply false g x = transport (congrArg (fun i ↦ act i x) (Bool.false_xor g).symm) :=
  Subsingleton.elim _ _

theorem multiply_unit_right (g : Bool) (x : W) :
    multiply g false x = transport (congrArg (fun i ↦ act i x) (Bool.xor_false g).symm) :=
  Subsingleton.elim _ _

/-- Both pastings, including the change of parentheses in C₂, on every object. -/
theorem multiply_assoc (g h k : Bool) (x : W) :
    compose (compose (actMap k (multiply g h x)) (multiply (g ^^ h) k x))
      (transport (congrArg (fun i ↦ act i x) (Bool.xor_assoc g h k))) =
    compose (multiply h k (act g x)) (multiply g (h ^^ k) x) := Subsingleton.elim _ _

/-- On *any* source with unequal components, compute the strict generator on labels
using arbitrary representatives `r`. No function of labels intertwines this action with
the transposition, even without assuming that the function lifts to a comparison functor. -/
theorem no_equivariant_map_of_unequal {X : Type u} {p : X → Bool} (hne : Unequal p)
    {r : Bool → X} (hr : ∀ b, p (r b) = b) {f : X → X}
    (map : ∀ x y, p x = p y → p (f x) = p (f y)) (sq : ∀ x, f (f x) = x)
    (e : Bool → Bool) : ¬ ∀ b, e (p (f (r b))) = onComponents swap (e b) := by
  intro h
  have he := h false
  rw [involution_preserves_component hne map sq, hr, swap, onComponents_lift] at he
  exact (Bool.eq_not_self _).mp he

/-- Even an equivariant map from a strict action on W to the coherent one is impossible. -/
theorem no_equivariant_map {f : W → W} (map : ∀ {x y}, WArrow x y → WArrow (f x) (f y))
    (sq : ∀ x, f (f x) = x) (e : Bool → Bool) :
    ¬ ∀ b, e (onComponents f b) = onComponents swap (e b) :=
  no_equivariant_map_of_unequal unequal component_rep (f := f)
    (fun x y h ↦ (map (x := x) (y := y) ⟨h⟩).down) sq e

/-- This also rules out a comparison from a different groupoid with unequal components.
At a single object, a comparison arrow would already give a fixed point of transposition.
Here `p` labels components and `e` is the comparison's object map. -/
theorem no_intertwiner {X : Type u} {p : X → Bool} (hne : Unequal p)
    {f : X → X} (map : ∀ x y, p x = p y → p (f x) = p (f y)) (sq : ∀ x, f (f x) = x)
    {e : X → W} (em : ∀ x y, p x = p y → component (e x) = component (e y)) (x : X) :
    ¬ Nonempty (WArrow (e (f x)) (swap (e x))) := by
  rintro ⟨a⟩
  have h := em (f x) x (involution_preserves_component hne map sq x)
  exact (Bool.eq_not_self _).mp (h.symm.trans (a.down.trans (component_rep _)))

example : move (pair false) = pair true ∧ (∀ b, onComponents move b = b) ∧
    onComponents swap false = true ∧ swap (swap (pair true)) ≠ pair true := by
  exact ⟨rfl, strict_trivial moveMap move_sq, rfl, by intro h; cases h⟩

example : ¬ ∀ b, (!onComponents move b) = onComponents swap (!b) :=
  no_equivariant_map moveMap move_sq Bool.not

/-- Even taking the moving comparison `swap` itself cannot produce a comparison arrow. -/
example : ¬ Nonempty (WArrow (swap (move single)) (swap (swap single))) := by
  refine no_intertwiner unequal (f := move) ?_ move_sq (e := swap) ?_ single
  · exact fun x y h ↦ (moveMap (x := x) (y := y) ⟨h⟩).down
  · exact fun x y h ↦ (liftMap Bool.not (x := x) (y := y) ⟨h⟩).down

end HigherToposTheory.Examples.UnequalComponents
