module

public import Examples.UnequalComponents

/-!
# Functorial padding of a thin middle groupoid (Hub #3400)

For both finite-fan clauses of
[HTT A.3.4.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=903),
write `Z` for the raw middle and `T` for the center. Use the component bijection of the
weak-equivalence leg to label both by the same two colors. Homs, as in `WArrow`, are lifted
equalities of colors. A square acts on **both** sets and may identify colors. Copies whose
tuples cease to be injections are sent to the old object, not to a newly chosen copy.

We use a small well-founded family of arity pairs. Instead of cardinal arithmetic, at each
arity take as labels *all predicates* on codes for the earlier copies. Cantor's argument
then gives strict inequality. The arity availability condition is local to a given fan;
choosing a simultaneous supply for a universe of fans is a separate size question. `G` is
a singleton in the ambient case and `Bool` with free translation in the projective case
([A.3.4.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=906)).
-/

@[expose] public section

namespace HigherToposTheory.Examples.UnequalComponents.Padding

noncomputable section

universe u

structure Arities where
  I : Type u
  A : I → Type u
  B : I → Type u
  earlier : I → I → Prop
  wf : WellFounded earlier

structure Middle where
  Z : Type u
  T : Type u
  p : Z → Bool
  t : T → Bool

/-- Data induced by a map of fans, including its common effect on components. -/
structure Square (D E : Middle.{u}) where
  raw : D.Z → E.Z
  center : D.T → E.T
  colors : Bool → Bool
  raw_eq : ∀ z, E.p (raw z) = colors (D.p z)
  center_eq : ∀ x, E.t (center x) = colors (D.t x)

variable {D E F : Middle.{u}} {R : Arities.{u}} {G : Type}

theorem Square.ext {f g : Square D E} (r : f.raw = g.raw) (c : f.center = g.center)
    (b : f.colors = g.colors) : f = g := by
  cases f; cases g; cases r; cases c; cases b; rfl

def identity (D : Middle) : Square D D := ⟨id, id, id, fun _ ↦ rfl, fun _ ↦ rfl⟩

def comp (f : Square D E) (g : Square E F) : Square D F where
  raw := g.raw ∘ f.raw
  center := g.center ∘ f.center
  colors := g.colors ∘ f.colors
  raw_eq z := (g.raw_eq _).trans (congrArg g.colors (f.raw_eq z))
  center_eq x := (g.center_eq _).trans (congrArg g.colors (f.center_eq x))

/-- The codes may overcount wildly: even noninjective tuples are allowed here. -/
def Code (R : Arities) (G : Type) (i : R.I) (L : ∀ j, R.earlier j i → Type u) : Type u :=
  R.A i ⊕ (Σ j : {j // R.earlier j i},
    R.A i × (R.A j.val → R.A i) × (R.B j.val → R.A i) × G × L j.val j.property)

def Label (R : Arities.{u}) (G : Type) : R.I → Type u :=
  R.wf.fix (C := fun _ ↦ Type u) fun i L ↦ Code R G i L → Prop

/-- A copy belongs to the component of its original `z`. -/
inductive Obj (R : Arities.{u}) (G : Type) (D : Middle.{u}) where
  | old (z : D.Z)
  | copy (z : D.Z) (i : R.I) (a : R.A i → D.Z ⊕ D.T) (b : R.B i → D.T)
      (g : G) (l : Label R G i) (ha : Function.Injective a) (hb : Function.Injective b)
      (hc : ∀ k, D.t (b k) = D.p z)

open Obj

def original : Obj R G D → D.Z
  | old z => z
  | copy z .. => z

def color (x : Obj R G D) := D.p (original x)

abbrev Arrow (x y : Obj R G D) := PLift (color x = color y)

/-- Retraction is surjective on objects and identifies the actual hom types. -/
theorem retracts : Function.LeftInverse (original (R := R) (G := G) (D := D)) old :=
  fun _ ↦ rfl

theorem color_surjective (h : Function.Surjective D.p) :
    Function.Surjective (color (R := R) (G := G) (D := D)) := by
  intro b
  obtain ⟨z, hz⟩ := h b
  exact ⟨old z, hz⟩

def toOriginal (x : Obj R G D) : Arrow x (old (original x)) := ⟨rfl⟩

open Classical in
def attach (z : D.Z) (i : R.I) (a : R.A i → D.Z ⊕ D.T) (b : R.B i → D.T)
    (g : G) (l : Label R G i) (hc : ∀ k, D.t (b k) = D.p z) : Obj R G D :=
  if h : Function.Injective a ∧ Function.Injective b then copy z i a b g l h.1 h.2 hc
  else old z

/-- Allow a map on the free coordinate to handle translation as well as fan maps. -/
def map (f : Square D E) (s : G → G) : Obj R G D → Obj R G E
  | old z => old (f.raw z)
  | copy z i a b g l _ _ hc =>
    attach (f.raw z) i (Sum.map f.raw f.center ∘ a) (f.center ∘ b) (s g) l
      (fun k ↦ (f.center_eq _).trans ((congrArg f.colors (hc k)).trans (f.raw_eq z).symm))

theorem original_map (f : Square D E) (s : G → G) (x : Obj R G D) :
    original (map f s x) = f.raw (original x) := by
  cases x with
  | old => rfl
  | copy => rw [map]; unfold attach; split <;> rfl

theorem color_map (f : Square D E) (s : G → G) (x : Obj R G D) :
    color (map f s x) = f.colors (color x) := by
  unfold color
  rw [original_map, f.raw_eq]

def mapArrow (f : Square D E) (s : G → G) {x y : Obj R G D} (a : Arrow x y) :
    Arrow (map f s x) (map f s y) :=
  ⟨(color_map _ _ _).trans ((congrArg f.colors a.down).trans (color_map _ _ _).symm)⟩

theorem map_id (x : Obj R G D) : map (identity D) id x = x := by
  cases x with
  | old => rfl
  | copy z i a b g l ha hb hc =>
    have e : Sum.map (id : D.Z → D.Z) (id : D.T → D.T) = id := by
      funext x; cases x <;> rfl
    rw [map]
    simp only [identity, e, Function.id_comp, id_eq]
    unfold attach
    rw [dite_eq_left ⟨ha, hb⟩]

/-- Collapse is permanent: postcomposition cannot repair a failed injection. -/
theorem map_comp (f : Square D E) (g : Square E F) (s t : G → G) (x : Obj R G D) :
    map g t (map f s x) = map (comp f g) (t ∘ s) x := by
  cases x with
  | old => rfl
  | copy z i a b c l ha hb hc =>
    have e : Sum.map (g.raw ∘ f.raw) (g.center ∘ f.center) =
        Sum.map g.raw g.center ∘ Sum.map f.raw f.center := by
      funext x; cases x <;> rfl
    simp only [map]
    simp only [comp, e]
    unfold attach
    by_cases h : Function.Injective (Sum.map f.raw f.center ∘ a) ∧ Function.Injective (f.center ∘ b)
    · rw [dite_eq_left h]; rfl
    · rw [dite_eq_right h, dite_eq_right]
      · rfl
      · exact fun k ↦ h ⟨fun _ _ d ↦ k.1 (congrArg (Sum.map g.raw g.center) d),
          fun _ _ d ↦ k.2 (congrArg g.center d)⟩

/-- A raw natural isomorphism determines the arrow on *every* copy. It is invertible
by symmetry and is the unique such arrow, even for squares collapsing different tuples. -/
def liftIso {f g : Square D E} (h : ∀ z, E.p (f.raw z) = E.p (g.raw z))
    (s t : G → G) (x : Obj R G D) : Arrow (map f s x) (map g t x) := by
  refine ⟨?_⟩
  unfold color
  rw [original_map, original_map, h]

def thenArrow {x y z : Obj R G D} (a : Arrow x y) (b : Arrow y z) : Arrow x z :=
  ⟨a.down.trans b.down⟩

theorem liftIso_natural {f g : Square D E} (h : ∀ z, E.p (f.raw z) = E.p (g.raw z))
    (s t : G → G) {x y : Obj R G D} (a : Arrow x y) :
    thenArrow (mapArrow f s a) (liftIso (f := f) (g := g) h s t y) =
      thenArrow (liftIso (f := f) (g := g) h s t x) (mapArrow g t a) := Subsingleton.elim _ _

theorem liftIso_vertical {f g k : Square D E} (h : ∀ z, E.p (f.raw z) = E.p (g.raw z))
    (j : ∀ z, E.p (g.raw z) = E.p (k.raw z)) (x : Obj R G D) :
    thenArrow (liftIso (f := f) (g := g) h id id x) (liftIso (f := g) (g := k) j id id x) =
      liftIso (f := f) (g := k) (fun z ↦ (h z).trans (j z)) id id x := Subsingleton.elim _ _

def transport {x y : Obj R G D} (e : x = y) : Arrow x y := ⟨congrArg color e⟩

/-- Horizontal pasting with the two changes of endpoints supplied by `map_comp`. -/
theorem liftIso_horizontal {f g : Square D E} {k l : Square E F}
    (h : ∀ z, E.p (f.raw z) = E.p (g.raw z)) (j : ∀ z, F.p (k.raw z) = F.p (l.raw z))
    (x : Obj R G D) :
    thenArrow (thenArrow (mapArrow k id (liftIso (f := f) (g := g) h id id x))
      (liftIso (f := k) (g := l) j id id (map g id x))) (transport (map_comp g l id id x)) =
    thenArrow (transport (map_comp f k id id x))
      (liftIso (f := comp f k) (g := comp g l) (fun z ↦
        (k.raw_eq _).trans ((congrArg k.colors (h z)).trans
          ((k.raw_eq _).symm.trans (j _)))) id id x) := Subsingleton.elim _ _

/-- A strict generator on the input; equality here includes the center's action. -/
def generator (f : Square D D) : Obj R Bool D → Obj R Bool D := map f Bool.not

theorem generator_sq {f : Square D D} (sq : comp f f = identity D) (x : Obj R Bool D) :
    generator f (generator f x) = x := by
  unfold generator
  rw [map_comp, sq, show Bool.not ∘ Bool.not = id from funext Bool.not_not, map_id]

/-- A strictly equivariant square stays strictly equivariant, not just up to iso. -/
theorem equivariant (f : Square D E) {a : Square D D} {b : Square E E}
    (h : comp a f = comp f b) (x : Obj R Bool D) :
    map f id (generator a x) = generator b (map f id x) := by
  unfold generator
  rw [map_comp, map_comp, h]; rfl

def coordinate : Obj R G D → Option G
  | old _ => none
  | copy _ _ _ _ g .. => some g

theorem coordinate_generator {f : Square D D} (sq : comp f f = identity D) (x : Obj R Bool D) :
    coordinate (generator f x) = (coordinate x).map Bool.not := by
  cases x with
  | old => rfl
  | copy z i a b c l ha hb hc =>
    have h := generator_sq sq (copy (R := R) z i a b c l ha hb hc)
    unfold generator at h ⊢
    simp only [map, attach] at h ⊢
    by_cases e : Function.Injective (Sum.map f.raw f.center ∘ a) ∧ Function.Injective (f.center ∘ b)
    · rw [dite_eq_left e]; rfl
    · rw [dite_eq_right e] at h
      cases h

/-- No new fixed objects, even for fixed raw objects and invariant tuples. -/
theorem free_copies {f : Square D D} (sq : comp f f = identity D) (x : Obj R Bool D)
    (h : generator f x = x) : x = old (original x) := by
  have e := coordinate_generator sq x
  rw [h] at e
  cases x with
  | old => rfl
  | copy _ _ _ _ c _ _ _ _ => exact False.elim ((Bool.eq_not_self c).mp (Option.some.inj e))

/-- Orbit-wise choices for the projective lifting step. For example `K` can encode
isomorphisms, with `allowed x` prescribing the source and the image of a lift of the
arrow from the original to `x`. No equivariance of the individual choices is needed.
The existence of those lifts from a folk isofibration is separate. -/
theorem extend_choices {K : Type u} {f : Square D D} (sq : comp f f = identity D)
    (actK : K → K) (inv : ∀ k, actK (actK k) = k) (allowed : Obj R Bool D → K → Prop)
    (stable : ∀ x k, allowed x k → allowed (generator f x) (actK k))
    (base : D.Z → K) (comm : ∀ z, base (f.raw z) = actK (base z))
    (ok : ∀ z, allowed (old z) (base z)) (avail : ∀ x, ∃ k, allowed x k) :
    ∃ lift : Obj R Bool D → K, (∀ z, lift (old z) = base z) ∧ (∀ x, allowed x (lift x)) ∧
      ∀ x, lift (generator f x) = actK (lift x) := by
  obtain ⟨pick, hp⟩ := Classical.axiomOfChoice avail
  let lift (x : Obj R Bool D) := match coordinate x with
    | none => base (original x)
    | some false => pick x
    | some true => actK (pick (generator f x))
  refine ⟨lift, fun _ ↦ rfl, ?_, ?_⟩
  · intro x
    unfold lift
    split
    · rename_i e
      cases x with
      | old z => exact ok z
      | copy => cases e
    · exact hp _
    · have h := stable _ _ (hp (generator f x))
      rwa [generator_sq sq] at h
  · intro x
    unfold lift
    rw [coordinate_generator sq]
    cases coordinate x with
    | none => exact (congrArg base (original_map f Bool.not x)).trans (comm _)
    | some b =>
      cases b <;> simp only [Option.map, Bool.not_false, Bool.not_true, generator_sq sq, inv]

/-- Insertion in a given factorization preserves the composite on the nose, with
strict compatibility on *both* sides of a map of factorizations. -/
theorem insert_square {X Y X' Y' : Type u} (f : Square D E) (s : G → G)
    (l : X → D.Z) (r : D.Z → Y) (l' : X' → E.Z) (r' : E.Z → Y')
    (a : X → X') (b : Y → Y') (hl : ∀ x, f.raw (l x) = l' (a x))
    (hr : ∀ z, b (r z) = r' (f.raw z)) :
    (∀ x, r (original (old (R := R) (G := G) (D := D) (l x))) = r (l x)) ∧
    (∀ x, map f s (old (R := R) (l x)) = old (l' (a x))) ∧
    ∀ x : Obj R G D, b (r (original x)) = r' (original (map f s x)) := by
  refine ⟨fun _ ↦ rfl, fun x ↦ congrArg old (hl x), fun x ↦ ?_⟩
  rw [original_map, hr]

/-- The arity test at one fan. In the paper's lexicographic indexing, use
`i = (|Z ⊕ T|, |T_large|)`: every pair admitting injections for the smaller color
is earlier. The test involves only the two input sets and the arities, not the
labels, padded objects or actions. -/
structure Gap (R : Arities.{u}) (D : Middle.{u}) (small large : Bool) where
  i : R.I
  into : R.A i → D.Z ⊕ D.T
  back : D.Z ⊕ D.T → R.A i
  into_inj : Function.Injective into
  back_inj : Function.Injective back
  tuple : R.B i → D.T
  inj : Function.Injective tuple
  valid : ∀ k, D.t (tuple k) = large
  prior : ∀ j (a : R.A j → D.Z ⊕ D.T) (b : R.B j → D.T),
    Function.Injective a → Function.Injective b → (∀ k, D.t (b k) = small) → R.earlier j i

variable {small large : Bool}

abbrev Fiber (R : Arities.{u}) (G : Type) (D : Middle.{u}) (c : Bool) :=
  {x : Obj R G D // color x = c}

abbrev EarlierCodes (R : Arities.{u}) (G : Type) (i : R.I) :=
  Code R G i (fun j _ ↦ Label R G j)

def encode (d : Gap R D small large) : Fiber R G D small → EarlierCodes R G d.i
  | ⟨old z, _⟩ => .inl (d.back (.inl z))
  | ⟨copy z j a b g l ha hb hc, h⟩ =>
    .inr ⟨⟨j, d.prior j a b ha hb (fun k ↦ (hc k).trans h)⟩,
      d.back (.inl z), d.back ∘ a, d.back ∘ Sum.inr ∘ b, g, l⟩

theorem encode_injective (d : Gap R D small large) :
    Function.Injective (encode (G := G) d) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ h
  apply Subtype.ext
  cases x <;> cases y <;> simp only [encode] at h
  · exact congrArg old (Sum.inl.inj (d.back_inj (Sum.inl.inj h)))
  · cases h
  · cases h
  · rename_i z j a b g l ha hb hc z' j' a' b' g' l' ha' hb' hc'
    have pair := Sigma.mk.inj (Sum.inr.inj h)
    have e : j = j' := congrArg Subtype.val pair.1
    subst j'
    obtain ⟨ez, rest⟩ := Prod.mk.inj (eq_of_heq pair.2)
    obtain ⟨ea, rest⟩ := Prod.mk.inj rest
    obtain ⟨eb, rest⟩ := Prod.mk.inj rest
    obtain ⟨eg, el⟩ := Prod.mk.inj rest
    have uz : z = z' := Sum.inl.inj (d.back_inj ez)
    have ua : a = a' := funext fun k ↦ d.back_inj (congrFun ea k)
    have ub : b = b' := funext fun k ↦ Sum.inr.inj (d.back_inj (congrFun eb k))
    subst z' a' b' g' l'
    rfl

/-- At the chosen arity, a single raw object realizes every label. -/
def realize (d : Gap R D small large) (g : G) (z : D.Z) (hz : D.p z = large)
    (l : Label R G d.i) : Fiber R G D large :=
  ⟨copy z d.i d.into d.tuple g l d.into_inj d.inj (fun k ↦ (d.valid k).trans hz.symm), hz⟩

theorem realize_injective (d : Gap R D small large) (g : G) (z : D.Z) (hz : D.p z = large) :
    Function.Injective (realize d g z hz) := by
  intro x y h
  have e := congrArg Subtype.val h
  simp only [realize] at e
  cases e
  rfl

theorem label_gap (i : R.I) (f : Label R G i → EarlierCodes R G i) : ¬ Function.Injective f := by
  have eq : Label R G i = (EarlierCodes R G i → Prop) := by
    unfold Label
    rw [WellFounded.fix_eq]
    rfl
  revert f
  rw [eq]
  intro f hf
  let P : EarlierCodes R G i → Prop := fun x ↦ ∃ p, f p = x ∧ ¬ p x
  have hn : ¬ P (f P) := by
    rintro ⟨p, ep, np⟩
    exact np (by rw [hf ep]; exact ⟨p, ep, np⟩)
  exact hn ⟨P, rfl, hn⟩

theorem no_embedding (d : Gap R D small large) (g : G) (z : D.Z) (hz : D.p z = large)
    (f : Fiber R G D large → Fiber R G D small) : ¬ Function.Injective f :=
  fun hf ↦ label_gap d.i _ ((encode_injective d).comp (hf.comp (realize_injective d g z hz)))

/-- Either ordering of the two colors is allowed. The padded component sets have
unequal cardinalities, even for infinite raw and center object sets. -/
theorem padded_unequal (d : Gap R D (!large) large) (g : G) (z : D.Z) (hz : D.p z = large) :
    Unequal (color (R := R) (G := G) (D := D)) := by
  rintro ⟨f, k, h, h'⟩
  cases large
  · exact no_embedding d g z hz f h.injective
  · exact no_embedding d g z hz k h'.injective

/-- One fixed arity system for *all* finite inputs. Ordering by sum suffices because
both coordinates are bounded and the second bound is strict. -/
def finiteArities : Arities.{0} where
  I := Nat × Nat
  A i := Fin i.1
  B i := Fin i.2
  earlier i j := i.1 + i.2 < j.1 + j.2
  wf := (measure fun i : Nat × Nat ↦ i.1 + i.2).wf

theorem tuple_bound {X : Type} {n : Nat} {f : Fin n → X} (hf : Function.Injective f)
    (xs : List X) (h : ∀ i, f i ∈ xs) : n ≤ xs.length := by
  have hn : ((List.finRange n).map f).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange n).imp (fun e d ↦ e (hf d)))
  have bound := hn.length_le_of_subset (l₂ := xs) (by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact h i)
  rwa [List.length_map, List.length_finRange] at bound

theorem get_injective {X : Type} {xs : List X} (h : xs.Nodup) : Function.Injective xs.get :=
  fun _ _ e ↦ Fin.ext (h.getElem_inj.mp e)

/-- No cardinal or arity hypothesis remains for finite enumerated inputs. Even the
smaller component's enumeration need only cover, not be irredundant. -/
def finiteGap {D : Middle.{0}} (large : Bool) (all : List (D.Z ⊕ D.T))
    (ha : all.Nodup) (cover : ∀ x, x ∈ all) (big little : List D.T) (hb : big.Nodup)
    (valid : ∀ x, x ∈ big → D.t x = large) (bound : ∀ x, D.t x = !large → x ∈ little)
    (lt : little.length < big.length) : Gap finiteArities D (!large) large where
  i := (all.length, big.length)
  into := all.get
  back x := Classical.choose (List.get_of_mem (cover x))
  into_inj := get_injective ha
  back_inj := Function.LeftInverse.injective (g := all.get)
    (fun x ↦ Classical.choose_spec (List.get_of_mem (cover x)))
  tuple := big.get
  inj := get_injective hb
  valid k := valid _ (List.getElem_mem k.isLt)
  prior _ _ _ ia ib h := Nat.add_lt_add_of_le_of_lt
    (tuple_bound ia all (fun _ ↦ cover _))
    (Nat.lt_of_le_of_lt (tuple_bound ib little (fun k ↦ bound _ (h k))) lt)

section Moving

open W

/-- The projective raw middle for the empty incoming fan at W: new objects only,
one free orbit per object of W. -/
def freeMiddle : Middle where
  Z := Bool × W
  T := W
  p z := component z.2
  t := component

def freeAction : Square freeMiddle freeMiddle where
  raw z := (!z.1, z.2)
  center := move
  colors := id
  raw_eq _ := rfl
  center_eq := component_move

theorem freeAction_sq : comp freeAction freeAction = identity freeMiddle := by
  have er : freeAction.raw ∘ freeAction.raw = id := by
    funext z
    exact Prod.ext (Bool.not_not z.1) rfl
  have ec : freeAction.center ∘ freeAction.center = id := funext move_sq
  exact Square.ext er ec rfl

/-- The raw map sends `(g,y)` to `g·y`. -/
def project (z : freeMiddle.Z) : W := if z.1 then move z.2 else z.2

theorem project_equivariant (z : freeMiddle.Z) :
    project (freeAction.raw z) = move (project z) := by
  obtain ⟨(_ | _), y⟩ := z
  · rfl
  · exact (move_sq y).symm

/-- Padded projection for the actual empty fan of clause (b). -/
def paddedProject (x : Obj finiteArities Bool freeMiddle) := project (original x)

theorem paddedProject_equivariant (x : Obj finiteArities Bool freeMiddle) :
    paddedProject (generator freeAction x) = move (paddedProject x) := by
  unfold paddedProject generator
  rw [original_map, project_equivariant]

theorem paddedProject_surjective : Function.Surjective paddedProject :=
  fun y ↦ ⟨old (false, y), rfl⟩

theorem paddedProject_color (x : Obj finiteArities Bool freeMiddle) :
    component (paddedProject x) = color x := by
  unfold paddedProject project
  split
  · exact component_move _
  · rfl

/-- The hom identification in the surjective, fully faithful criterion. -/
theorem paddedProject_homs (x y : Obj finiteArities Bool freeMiddle) :
    WArrow (paddedProject x) (paddedProject y) = Arrow x y := by
  unfold WArrow Arrow
  rw [paddedProject_color, paddedProject_color]

/-- Object part of projective cofibrancy of this particular padded replacement:
any equivariant object map to the base of an equivariant surjection lifts strictly.
In a folk trivial fibration the remaining arrow lifts are unique by full faithfulness. -/
theorem free_lift {K Y : Type} (k : K → K) (hk : ∀ x, k (k x) = x)
    (y : Y → Y) (q : K → Y) (surj : Function.Surjective q) (eq : ∀ x, q (k x) = y (q x))
    (a : Obj finiteArities Bool freeMiddle → Y) (ha : ∀ x, a (generator freeAction x) = y (a x)) :
    ∃ b : Obj finiteArities Bool freeMiddle → K,
      (∀ x, q (b x) = a x) ∧ ∀ x, b (generator freeAction x) = k (b x) := by
  obtain ⟨s, hs⟩ := Classical.axiomOfChoice surj
  let base (z : freeMiddle.Z) :=
    let t := s (a (old (false, z.2)))
    if z.1 then k t else t
  have comm : ∀ z, base (freeAction.raw z) = k (base z) := by
    rintro ⟨(_ | _), w⟩
    · rfl
    · exact (hk _).symm
  have ok : ∀ z, q (base z) = a (old z) := by
    rintro ⟨(_ | _), w⟩
    · exact hs _
    · exact (eq _).trans ((congrArg y (hs _)).trans (ha (old (false, w))).symm)
  obtain ⟨b, _, hb, he⟩ := extend_choices freeAction_sq k hk (fun x v ↦ q v = a x)
    (fun x v h ↦ (eq v).trans ((congrArg y h).trans (ha x).symm)) base comm ok (fun x ↦ surj _)
  exact ⟨b, hb, he⟩

def freeGap : Gap finiteArities freeMiddle false true := by
  refine finiteGap true
    [.inl (false, single), .inl (false, pair false), .inl (false, pair true),
     .inl (true, single), .inl (true, pair false), .inl (true, pair true),
     .inr single, .inr (pair false), .inr (pair true)] ?_ ?_
    [pair false, pair true] [single] ?_ ?_ ?_ (by decide)
  · simp [freeMiddle, List.nodup_cons]
  · rintro (⟨(_ | _), (_ | (_ | _))⟩ | (_ | (_ | _))) <;> simp
  · simp [freeMiddle, List.nodup_cons]
  · intro x hx
    cases x with
    | single => cases hx with | tail _ h => cases h with | tail _ k => cases k
    | pair => rfl
  · rintro (_ | i) h
    · exact List.mem_cons_self
    · cases h

/-- Label existence does not require evaluating the recursive tower. -/
def blank (R : Arities) (G : Type) (i : R.I) : Label R G i := by
  unfold Label
  rw [WellFounded.fix_eq]
  exact fun _ ↦ False

def extra : Obj finiteArities Bool freeMiddle :=
  (realize freeGap false (false, pair false) rfl (blank _ _ _)).val

example : generator freeAction extra ≠ extra ∧
    generator freeAction (generator freeAction extra) = extra ∧
    project (original (generator freeAction extra)) = pair true ∧
    Unequal (color (R := finiteArities) (G := Bool) (D := freeMiddle)) := by
  refine ⟨fun h ↦ ?_, generator_sq freeAction_sq _, ?_,
    padded_unequal (large := true) freeGap false (false, pair false) rfl⟩
  · have e := free_copies freeAction_sq extra h
    cases e
  · exact paddedProject_equivariant extra

example : ∃ b : Obj finiteArities Bool freeMiddle → Bool × W,
    (∀ x, (b x).2 = paddedProject x) ∧ (b (generator freeAction extra)).1 ≠ (b extra).1 := by
  obtain ⟨b, hb, he⟩ := free_lift (K := Bool × W) (fun v ↦ (!v.1, move v.2))
    (fun v ↦ Prod.ext (Bool.not_not _) (move_sq _)) move Prod.snd (fun w ↦ ⟨(false, w), rfl⟩)
    (fun _ ↦ rfl) paddedProject paddedProject_equivariant
  refine ⟨b, hb, ?_⟩
  rw [he]
  exact fun e ↦ (Bool.not_eq_self _).mp e

/-- A non-injective equivariant endomorphism of the input, induced by sending all
of W to the isolated object. The tuple of the two distinct objects collapses. -/
def collapse : Square freeMiddle freeMiddle where
  raw z := (z.1, single)
  center _ := single
  colors _ := false
  raw_eq _ := rfl
  center_eq _ := rfl

example : map collapse id extra = old (false, single) ∧
    map collapse id (generator freeAction extra) = old (true, single) := by
  have eq : map collapse id extra = old (false, single) := by
    unfold extra realize
    simp only [map, attach]
    rw [dite_eq_right]
    · rfl
    · intro h
      have e : (0 : Fin 2) = 1 := h.2 rfl
      cases e
  refine ⟨eq, ?_⟩
  rw [equivariant collapse (b := freeAction) rfl, eq]
  rfl

/-- The obstruction applies to this very replacement, not only to W. -/
example (e : Obj finiteArities Bool freeMiddle → W)
    (he : ∀ x y, color x = color y → component (e x) = component (e y)) :
    ¬ Nonempty (WArrow (e (generator freeAction extra)) (swap (e extra))) := by
  refine no_intertwiner (p := color) (f := generator freeAction)
    (padded_unequal (large := true) freeGap false (false, pair false) rfl)
    ?_ (generator_sq freeAction_sq) he extra
  exact fun _ _ h ↦ (mapArrow freeAction Bool.not ⟨h⟩).down

/-- Forgetting the action, padding the same raw middle uses just a singleton
coordinate. The lifted transformation on a copy may connect distinct objects. -/
example : Unequal (color (R := finiteArities) (G := Unit) (D := freeMiddle)) ∧
    ∃ x : Obj finiteArities Unit freeMiddle, map freeAction id x ≠ x ∧
      Nonempty (Arrow (map freeAction id x) x) := by
  let x := (realize freeGap () (false, pair false) rfl (blank _ _ _)).val
  refine ⟨padded_unequal (large := true) freeGap () (false, pair false) rfl, x, ?_, ?_⟩
  · intro h
    have e := congrArg original h
    rw [original_map] at e
    cases e
  · have a := liftIso (f := freeAction) (g := identity _) (fun _ ↦ rfl) id id x
    rw [map_id] at a
    exact ⟨a⟩

end Moving

end

end HigherToposTheory.Examples.UnequalComponents.Padding
