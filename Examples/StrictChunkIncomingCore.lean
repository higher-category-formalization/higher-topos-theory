module

public import Examples.StrictChunkFactorization
public import Mathlib.CategoryTheory.Core
public import Mathlib.CategoryTheory.Thin
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# The action on mapping groupoids of incoming arrows (Hub #3400)

For [HTT A.3.4.1(b)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=903), consider
arrows into a two-component thin groupoid. We allow arbitrary thin sources, in particular
an empty source. A map of arrows here is a strictly commutative square; it must commute
strictly with the two involutions, which can be identities. Its transformations are pairs
of natural isomorphisms. `input_constraints` checks the three compatibility conditions on
these pairs. We construct the functor on mapping groupoids, including its compatibility
with composition, the action, and both legs, and take its ordinary nerve.

This treats the arrow *after* forming the coproduct. It does not construct that coproduct
as an enriched functor of fans, choose simultaneous arities, or identify any coherent nerve.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor

namespace HigherToposTheory.Examples.UnequalComponents.Padding.Incoming

noncomputable section

universe u

structure Input where
  X : Type u
  Y : Type u
  [catX : SmallCategory X]
  [catY : SmallCategory Y]
  [thinX : Quiver.IsThin X]
  [thinY : Quiver.IsThin Y]
  F : X ⥤ Y
  A : X ⥤ X
  B : Y ⥤ Y
  aa : A ⋙ A = 𝟭 X
  bb : B ⋙ B = 𝟭 Y
  comm : A ⋙ F = F ⋙ B
  p : Y → Bool
  surj : Function.Surjective p
  hc : ∀ i j : Y, Nonempty (i ⟶ j) ↔ p i = p j
  unequal : Unequal p

attribute [instance] Input.catX Input.catY Input.thinX Input.thinY

namespace Input

variable (R : Arities.{u}) (d e k : Input.{u})

def data : Data d.X d.Y := fromFunctor d.F d.A d.B d.aa d.bb d.comm d.p d.hc d.unequal

abbrev Z := Padded R d.data

def incl : d.X ⥤ d.Z R := inclusion d.data d.hc d.F (fun _ ↦ rfl)

def proj : d.Z R ⥤ d.Y := projection d.data d.hc

structure Maps where
  S : d.X ⥤ e.X
  T : d.Y ⥤ e.Y
  square : d.F ⋙ T = S ⋙ e.F
  source : d.A ⋙ S = S ⋙ e.A
  target : d.B ⋙ T = T ⋙ e.B

instance mapsGroupoid : Groupoid (Maps d e) where
  Hom s t := (s.S ≅ t.S) × (s.T ≅ t.T)
  id _ := (Iso.refl _, Iso.refl _)
  comp a b := (a.1 ≪≫ b.1, a.2 ≪≫ b.2)
  inv a := (a.1.symm, a.2.symm)
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _
  inv_comp _ := Subsingleton.elim _ _
  comp_inv _ := Subsingleton.elim _ _

instance mapsThin : Quiver.IsThin (Maps d e) := fun s t ↦
  inferInstanceAs (Subsingleton ((s.S ≅ t.S) × (s.T ≅ t.T)))

def sources : Maps d e ⥤ Core (d.X ⥤ e.X) where
  obj s := ⟨s.S⟩
  map a := ⟨a.1⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def targets : Maps d e ⥤ Core (d.Y ⥤ e.Y) where
  obj s := ⟨s.T⟩
  map a := ⟨a.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

section

variable {J X Y : Type u} [SmallCategory J] [SmallCategory X] [SmallCategory Y]

theorem core_ext [Quiver.IsThin Y] {P Q : J ⥤ Core (X ⥤ Y)}
    (h : ∀ j, (P.obj j).of = (Q.obj j).of) : P = Q :=
  CategoryTheory.Functor.ext (fun j ↦ congrArg Core.mk (h j))
    (fun _ _ _ ↦ Core.hom_ext (Subsingleton.elim _ _))

end

/-- Strict compatibility on the entire groupoid, not just its objects. -/
theorem input_constraints :
    targets d e ⋙ ((whiskeringLeft _ _ _).obj d.F).core =
      sources d e ⋙ ((whiskeringRight _ _ _).obj e.F).core ∧
    sources d e ⋙ ((whiskeringLeft _ _ _).obj d.A).core =
      sources d e ⋙ ((whiskeringRight _ _ _).obj e.A).core ∧
    targets d e ⋙ ((whiskeringLeft _ _ _).obj d.B).core =
      targets d e ⋙ ((whiskeringRight _ _ _).obj e.B).core :=
  ⟨core_ext (fun s ↦ s.square), core_ext (fun s ↦ s.source), core_ext (fun s ↦ s.target)⟩

variable {d e k}

def Maps.change (s : Maps d e) : Change d.data e.data :=
  makeChange d.surj s.S.obj s.T.obj (congr_obj s.square) (congr_obj s.source)
    (congr_obj s.target) (by
      intro i j h
      obtain ⟨a⟩ := (d.hc i j).mpr h
      exact (e.hc _ _).mp ⟨s.T.map a⟩)

def Maps.unit (d : Input) : Maps d d := ⟨𝟭 _, 𝟭 _, rfl, rfl, rfl⟩

def Maps.paste (s : Maps d e) (t : Maps e k) : Maps d k where
  S := s.S ⋙ t.S
  T := s.T ⋙ t.T
  square := (congrArg (· ⋙ t.T) s.square).trans (congrArg (s.S ⋙ ·) t.square)
  source := (congrArg (· ⋙ t.S) s.source).trans (congrArg (s.S ⋙ ·) t.source)
  target := (congrArg (· ⋙ t.T) s.target).trans (congrArg (s.T ⋙ ·) t.target)

variable (d e k)

def pasting : Maps d e × Maps e k ⥤ Maps d k where
  obj p := p.1.paste p.2
  map a := (NatIso.hcomp a.1.1 a.2.1, NatIso.hcomp a.1.2 a.2.2)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

def onCore : Maps d e ⥤ Core (d.Z R ⥤ e.Z R) where
  obj s := ⟨changeFunctor s.change⟩
  map {s t} a := ⟨changeIso (s := s.change) (t := t.change)
    (fun y ↦ (e.hc _ _).mp ⟨a.2.hom.app y⟩)⟩
  map_id _ := Core.hom_ext (Subsingleton.elim _ _)
  map_comp _ _ := Core.hom_ext (Subsingleton.elim _ _)

theorem onCore_unit : (onCore R d d).obj (Maps.unit d) = ⟨𝟭 _⟩ := by
  have h : (Maps.unit d).change = refl d.data := Change.ext d.surj rfl rfl
  exact congrArg Core.mk ((congrArg (changeFunctor (R := R)) h).trans (change_unit d.data))

def horizontal : Core (d.Z R ⥤ e.Z R) × Core (e.Z R ⥤ k.Z R) ⥤ Core (d.Z R ⥤ k.Z R) where
  obj p := ⟨p.1.of ⋙ p.2.of⟩
  map a := ⟨NatIso.hcomp a.1.iso a.2.iso⟩
  map_id _ := Core.hom_ext (Subsingleton.elim _ _)
  map_comp _ _ := Core.hom_ext (Subsingleton.elim _ _)

theorem onCore_comp :
    ((onCore R d e).prod (onCore R e k)) ⋙ horizontal R d e k =
      pasting d e k ⋙ onCore R d k := by
  apply core_ext
  rintro ⟨s, t⟩
  have h : chain s.change t.change = (s.paste t).change := Change.ext d.surj rfl rfl
  exact (change_comp s.change t.change).trans (congrArg changeFunctor h)

theorem onCore_equivariant :
    onCore R d e ⋙ ((whiskeringLeft _ _ _).obj (rotate d.data)).core =
      onCore R d e ⋙ ((whiskeringRight _ _ _).obj (rotate e.data)).core :=
  core_ext (fun s ↦ change_equivariant s.change)

theorem onCore_legs :
    onCore R d e ⋙ ((whiskeringLeft _ _ _).obj (d.incl R)).core =
      sources d e ⋙ ((whiskeringRight _ _ _).obj (e.incl R)).core ∧
    targets d e ⋙ ((whiskeringLeft _ _ _).obj (d.proj R)).core =
      onCore R d e ⋙ ((whiskeringRight _ _ _).obj (e.proj R)).core := by
  have h (s : Maps d e) := change_legs (R := R) d.data d.hc d.F (fun _ ↦ rfl)
    e.hc e.F (fun _ ↦ rfl) s.change s.S s.T (fun _ ↦ rfl) (fun _ ↦ rfl)
  exact ⟨core_ext (fun s ↦ (h s).1), core_ext (fun s ↦ (h s).2)⟩

def onNerve : nerve (Maps d e) ⟶ nerve (Core (d.Z R ⥤ e.Z R)) := nerveMap (onCore R d e)

/-- Every degeneracy of the identity square is sent to the identity chain. -/
theorem onNerve_unit (n : SimplexCategoryᵒᵖ) :
    (onNerve R d d).app n ((CategoryTheory.Functor.const _).obj (Maps.unit d)) =
      (CategoryTheory.Functor.const _).obj ⟨𝟭 _⟩ := by
  rw [← onCore_unit R d]
  exact CategoryTheory.Functor.ext (fun _ ↦ rfl)
    (fun _ _ _ ↦ Core.hom_ext (Subsingleton.elim _ _))

/-- Composition on a pair of simplices of any dimension. The pairing is the one
used by `HigherToposTheory.nerveProdComparison`, i.e. pointwise pairing of chains. -/
theorem onNerve_comp (n : SimplexCategoryᵒᵖ) (x : (nerve (Maps d e)).obj n)
    (y : (nerve (Maps e k)).obj n) :
    (nerveMap (horizontal R d e k)).app n
        (((onNerve R d e).app n x).prod' ((onNerve R e k).app n y)) =
      (onNerve R d k).app n ((nerveMap (pasting d e k)).app n (x.prod' y)) :=
  congrArg (fun F ↦ (nerveMap F).app n (x.prod' y)) (onCore_comp R d e k)

theorem onNerve_equivariant :
    onNerve R d e ≫ nerveMap ((whiskeringLeft _ _ _).obj (rotate d.data)).core =
      onNerve R d e ≫ nerveMap ((whiskeringRight _ _ _).obj (rotate e.data)).core :=
  congrArg nerveMap (onCore_equivariant R d e)

theorem onNerve_legs :
    onNerve R d e ≫ nerveMap ((whiskeringLeft _ _ _).obj (d.incl R)).core =
      nerveMap (sources d e) ≫ nerveMap ((whiskeringRight _ _ _).obj (e.incl R)).core ∧
    nerveMap (targets d e) ≫ nerveMap ((whiskeringLeft _ _ _).obj (d.proj R)).core =
      onNerve R d e ≫ nerveMap ((whiskeringRight _ _ _).obj (e.proj R)).core :=
  ⟨congrArg nerveMap (onCore_legs R d e).1, congrArg nerveMap (onCore_legs R d e).2⟩

section Moving

open W Opposite
open scoped Simplicial

def movingInput : Input :=
  Input.mk W W moving moving moving moving_sq moving_sq rfl component
    (fun b ↦ ⟨rep b, component_rep b⟩) moving_homs UnequalComponents.unequal

def movingSquare : Maps movingInput movingInput := ⟨moving, moving, rfl, rfl, rfl⟩

def movingEdge : movingSquare ⟶ Maps.unit movingInput :=
  let i : moving ≅ 𝟭 W := comparison (fun x ↦ ⟨component_move x⟩)
  (i, i)

/-- The image edge has different endpoints, even evaluated at a new copy and then
projected to W. The two objects are isomorphic but not equal. -/
example :
    let edge := (onNerve finiteArities movingInput movingInput).app (op ⦋1⦌)
      (ComposableArrows.mk₁ movingEdge)
    let eval (f : Core (movingInput.Z finiteArities ⥤ movingInput.Z finiteArities)) :=
      (movingInput.proj finiteArities).obj (f.of.obj movingCopy)
    eval edge.left = pair false ∧ eval edge.right = pair true := by
  exact ⟨(right_natural movingSquare.change movingCopy).symm,
    (right_natural (Maps.unit movingInput).change movingCopy).symm⟩

end Moving

end Input

end

end HigherToposTheory.Examples.UnequalComponents.Padding.Incoming
