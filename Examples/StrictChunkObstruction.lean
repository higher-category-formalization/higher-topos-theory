module

public import Examples.UnequalComponents
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Groupoid

/-!
# The finite categorical obstruction in Hub #3400

In the folk-model example for [HTT 4.2.4.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=276)
and [A.3.4.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=908), a strict action of C₂
is determined by a functor `F` satisfying `F ⋙ F = 𝟭 _`. The coherent transposition has an
isomorphism instead of this equality. Here we work with ordinary functors and natural
isomorphisms. The normalized action's compositors are those of `multiply`; the two unit
laws and associativity were checked objectwise in `Examples.UnequalComponents`.

This is not yet a simplicial counterexample. In particular, the ambient and projective
simplicially functorial factorizations for *both* finite-fan clauses of A.3.4.1, needed
for A.3.4.9, are not established here. Nor do we identify the action with a vertex of
the derived diagram category or compare the literal restriction on coherent nerves.
-/

@[expose] public section

open CategoryTheory

namespace HigherToposTheory.Examples.UnequalComponents

noncomputable section

universe u v

instance : SmallCategory W where
  Hom := WArrow
  id _ := ⟨rfl⟩
  comp a b := compose a b
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

instance (x y : W) : Subsingleton (x ⟶ y) := inferInstanceAs (Subsingleton (WArrow x y))

instance : IsGroupoid W := by
  constructor
  intro x y a
  exact ⟨⟨reverse a, compose_reverse a, reverse_compose a⟩⟩

def arrowIso {x y : W} (a : WArrow x y) : x ≅ y where
  hom := a
  inv := reverse a
  hom_inv_id := compose_reverse a
  inv_hom_id := reverse_compose a

theorem iso_iff_component (x y : W) : Nonempty (x ≅ y) ↔ component x = component y :=
  ⟨fun ⟨i⟩ ↦ (show WArrow x y from i.hom).down, fun h ↦ ⟨arrowIso ⟨h⟩⟩⟩

def endofunctor (f : W → W) (m : ∀ {x y}, WArrow x y → WArrow (f x) (f y)) : W ⥤ W where
  obj := f
  map a := m a
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

def comparison {F G : W ⥤ W} (a : ∀ x, WArrow (F.obj x) (G.obj x)) : F ≅ G :=
  NatIso.ofComponents (fun x ↦ arrowIso (a x)) (fun _ ↦ Subsingleton.elim _ _)

/-- All functions lift. This is surjectivity on objects for the component-function map
out of the core of the endofunctor category. -/
theorem lift_components (s : Bool → Bool) : ∃ F : W ⥤ W, onComponents F.obj = s :=
  ⟨endofunctor (lift s) (liftMap s), funext (onComponents_lift s)⟩

/-- The fibers of that map are indiscrete groupoids, not just connected. -/
theorem component_fiber (F G : W ⥤ W) (h : onComponents F.obj = onComponents G.obj) :
    ∃! _ : F ≅ G, True := by
  obtain ⟨a⟩ := (same_components_iff (f := F.obj) (g := G.obj) F.map G.map).mp h
  refine ⟨comparison a, trivial, ?_⟩
  intro i _
  apply Iso.ext
  apply NatTrans.ext
  funext x
  exact Subsingleton.elim _ _

theorem components_of_iso {F G : W ⥤ W} (i : F ≅ G) : onComponents F.obj = onComponents G.obj :=
  (same_components_iff (f := F.obj) (g := G.obj) F.map G.map).mpr ⟨i.hom.app⟩

theorem components_comp (F G : W ⥤ W) (b : Bool) :
    onComponents (F ⋙ G).obj b = onComponents G.obj (onComponents F.obj b) :=
  (onComponents_component (f := G.obj) G.map (F.obj (rep b))).symm

def action (g : Bool) : W ⥤ W := endofunctor (act g) (actMap g)

theorem action_unit : action false = 𝟭 W :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)

def compositor (g h : Bool) : action g ⋙ action h ≅ action (g ^^ h) :=
  NatIso.ofComponents (fun x ↦ arrowIso (multiply g h x)) (fun a ↦ multiply_natural g h a)

def squareIso : action true ⋙ action true ≅ 𝟭 W :=
  comparison (multiply true true)

/-- The generator is self-inverse up to isomorphism. -/
def transposition : W ≌ W where
  functor := action true
  inverse := action true
  unitIso := squareIso.symm
  counitIso := squareIso
  functor_unitIso_comp _ := Subsingleton.elim _ _

theorem transposition_components (b : Bool) :
    onComponents transposition.functor.obj b = !b := onComponents_lift Bool.not b

/-- The only non-unit coherence equation for a normalized weak involution. -/
theorem transposition_coherence (x : W) :
    (action true).map (squareIso.hom.app x) = squareIso.hom.app ((action true).obj x) :=
  Subsingleton.elim _ _

theorem strict_components (F : W ⥤ W) (sq : F ⋙ F = 𝟭 W) (b : Bool) :
    onComponents F.obj b = b :=
  strict_trivial (f := F.obj) F.map (fun x ↦ CategoryTheory.Functor.congr_obj sq x) b

/-- No equivalence between the two C₂-sets, even allowing arbitrary relabeling. -/
theorem no_equivariant_equivalence (F : W ⥤ W) (sq : F ⋙ F = 𝟭 W) :
    ¬ ∃ e : Bool ≃ Bool, ∀ b,
      e (onComponents F.obj b) = onComponents transposition.functor.obj (e b) := by
  rintro ⟨e, h⟩
  exact no_equivariant_map (f := F.obj) F.map (fun x ↦ CategoryTheory.Functor.congr_obj sq x) e h

/-- The source need not be W. For any groupoid with two unequal components, no
categorical equivalence can intertwine its strict generator with the weak one. -/
theorem no_equivariant_equivalence_of_groupoid {X : Type u} [Category.{v} X]
    {p : X → Bool}
    (hp : Function.Surjective p) (hc : ∀ x y, Nonempty (x ⟶ y) ↔ p x = p y)
    (hne : Unequal p) (F : X ⥤ X) (sq : F ⋙ F = 𝟭 X) (E : X ≌ W) :
    ¬ Nonempty (F ⋙ E.functor ≅ E.functor ⋙ transposition.functor) := by
  obtain ⟨x, _⟩ := hp false
  rintro ⟨i⟩
  refine no_intertwiner hne (f := F.obj) ?_ (fun y ↦ CategoryTheory.Functor.congr_obj sq y)
    (e := E.functor.obj) ?_ x ⟨i.hom.app x⟩
  · intro a b h
    obtain ⟨u⟩ := (hc a b).mpr h
    exact (hc _ _).mp ⟨F.map u⟩
  · intro a b h
    obtain ⟨u⟩ := (hc a b).mpr h
    exact (show WArrow (E.functor.obj a) (E.functor.obj b) from E.functor.map u).down

/-- A nonidentity strict generator on the same groupoid. -/
def moving : W ⥤ W := endofunctor move moveMap

theorem moving_sq : moving ⋙ moving = 𝟭 W :=
  CategoryTheory.Functor.ext (fun x ↦ move_sq x) (fun _ _ _ ↦ Subsingleton.elim _ _)

example : moving.obj (.pair false) = .pair true ∧
    onComponents moving.obj false = false ∧ onComponents transposition.functor.obj false = true ∧
    ¬ Nonempty (moving ⋙ transposition.functor ≅ transposition.functor ⋙ transposition.functor) := by
  refine ⟨rfl, strict_components moving moving_sq false, rfl, ?_⟩
  exact no_equivariant_equivalence_of_groupoid (p := component) (fun b ↦ ⟨rep b, component_rep b⟩)
    (fun x y ↦ ⟨fun ⟨a⟩ ↦ (show WArrow x y from a).down, fun h ↦ ⟨⟨h⟩⟩⟩)
    unequal moving moving_sq transposition

end

end HigherToposTheory.Examples.UnequalComponents
