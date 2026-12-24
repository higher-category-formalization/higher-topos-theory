module

public import HigherToposTheory.Chapter1.SimplicialCategoryProducts
public import HigherToposTheory.Chapter1.SimplicialNerve
public import HigherToposTheory.Chapter2.JoyalBergnerComparison
public import HigherToposTheory.Chapter3.EnrichedModel.WalkingArrow
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-!
# Noncofibrancy of the product of two cofibrant walking arrows

Simplicial-enrichment witness for the product obstruction mentioned in
[HTT Remark 1.2.7.1, printed p. 39](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=57)
(April 9, 2017): the walking arrow `[1]` is cofibrant in the Bergner model structure on small
simplicial categories, while its categorical product `[1] × [1]` is not.

We model `[1]` as the Book's walking arrow `WalkingArrow.Obj (𝟙_ SSet)` and show it has the
left lifting property against `JoyalBergner.bergnerGenerators.rlp` (hence is cofibrant in every
model structure on `SmallSimplicialCategory` whose cofibrations are the weak saturation of
`JoyalBergner.bergnerGenerators`). To refute cofibrancy of any binary product `P` of two copies of
the walking arrow (in particular `SimplicialCategoryProduct.obj W W`), we construct a four-object
simplicially enriched resolution `Res` over the commuting square `Sq`:

* all comparable hom simplicial sets except the long diagonal are points, and incomparable homs
  are empty;
* on the long diagonal from `(0, 0)` to `(1, 1)`, the hom simplicial set is the nerve of the
  codiscrete groupoid on the two composites `viaA` and `viaB`, which are connected by a 1-simplex
  `viaEdge` yet remain distinct vertices;
* the strict enriched projection `resolution : Res ⟶ Sq` is surjective on objects and has the right
  lifting property against all simplicial monomorphisms on every hom, so it lies in
  `JoyalBergner.bergnerGenerators.rlp` (and in `JoyalBergner.bergnerWeakEquivalences`);
* functoriality forces any strict enriched section `Sq ⟶ Res` to identify `viaA` and `viaB`,
  yielding a contradiction.

Scope note: this module proves the simplicial-enrichment product obstruction and does not claim a
direct compactly generated / topological enrichment counterpart or the remaining assertions of
HTT Remark 1.2.7.1.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory EnrichedCategory Opposite
open HomotopicalAlgebra MorphismProperty

universe u

namespace HigherToposTheory.WalkingArrowProduct

/-! ### Codiscrete label nerves and labeled simplicial categories -/

/-- The nerve of the codiscrete groupoid on a type `A`: an `n`-simplex is an `(n + 1)`-tuple of
elements of `A`. -/
def labelNerve (A : Type u) : SSet.{u} where
  obj d := Fin (d.unop.len + 1) → A
  map f := ↾fun x i ↦ x (f.unop.toOrderHom i)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Functoriality of `labelNerve` on maps of types. -/
def labelMap {A B : Type u} (f : A → B) : labelNerve A ⟶ labelNerve B where
  app _ := ↾fun x i ↦ f (x i)
  naturality _ _ _ := rfl

open scoped Simplicial in
/-- Any map out of the vertices of a simplicial set `K` extends uniquely to a map into
`labelNerve A`. -/
def labelLift {K : SSet.{u}} {A : Type u} (f : K _⦋0⦌ → A) : K ⟶ labelNerve A where
  app d := ↾fun x i ↦ f (K.map (SimplexCategory.const ⦋0⦌ d.unop i).op x)
  naturality d e t := by
    ext x
    funext i
    change f (K.map _ (K.map t x)) = f (K.map _ x)
    rw [← Functor.map_comp_apply]
    rfl

open scoped Simplicial in
/-- Maps into `labelNerve A` are determined by their action on 0-simplices. -/
theorem label_eq_on_vertices {K : SSet.{u}} {A : Type u} {f g : K ⟶ labelNerve A}
    (h : ∀ x : K _⦋0⦌, f.app _ x 0 = g.app _ x 0) : f = g := by
  ext d x
  funext i
  let k := (SimplexCategory.const ⦋0⦌ d.unop i).op
  have hh := h (K.map k x)
  rw [NatTrans.naturality_apply f k x, NatTrans.naturality_apply g k x] at hh
  exact hh

open scoped Simplicial in
/-- Every surjection induces a map of codiscrete label nerves with the right lifting property
against every simplicial monomorphism. -/
theorem labelMap_lifts_monos {A B : Type u} {q : A → B} (hq : Function.Surjective q)
    {K L : SSet.{u}} (i : K ⟶ L) [Mono i] : HasLiftingProperty i (labelMap q) := by
  classical
  obtain ⟨back, hb⟩ := hq.hasRightInverse
  constructor
  intro f g sq
  let l₀ (y : L _⦋0⦌) : A :=
    if h : ∃ x, i.app _ x = y then f.app _ h.choose 0 else back (g.app _ y 0)
  have hi := (mono_iff_injective (i.app (op ⦋0⦌))).mp inferInstance
  have left (x : K _⦋0⦌) : l₀ (i.app _ x) = f.app _ x 0 := by
    have hx : ∃ z, i.app _ z = i.app _ x := ⟨x, rfl⟩
    simp only [l₀, dite_eq_left hx]
    rw [hi hx.choose_spec]
  have right (y : L _⦋0⦌) : q (l₀ y) = g.app _ y 0 := by
    by_cases hy : ∃ x, i.app _ x = y
    · obtain ⟨x, rfl⟩ := hy
      rw [left]
      exact congrFun (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) x) 0
    · simp only [l₀, dite_eq_right hy]
      exact hb _
  have vtx (y : L _⦋0⦌) : (labelLift l₀).app _ y 0 = l₀ y := by
    change l₀ (L.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y) = l₀ y
    have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
    rw [h]
    simp
  refine ⟨⟨⟨labelLift l₀, label_eq_on_vertices (fun x ↦ ?_),
    label_eq_on_vertices (fun y ↦ ?_)⟩⟩⟩
  · exact (vtx _).trans (left x)
  · exact (congrArg q (vtx y)).trans (right y)

/-- A surjection induces a map of label nerves in `(monomorphisms SSet).rlp`. -/
theorem labelMap_rlp_monomorphisms {A B : Type u} {q : A → B} (hq : Function.Surjective q) :
    (monomorphisms SSet.{u}).rlp (labelMap q) :=
  fun _ _ i hi ↦
    let : Mono i := hi
    labelMap_lifts_monos hq i

/-- Wrapper attaching the codiscrete-nerve simplicial enrichment to an ordinary category. -/
structure Lab (C : Type u) where
  obj : C

/-- Simplicial enrichment of an ordinary category via `labelNerve` on hom-types. -/
instance labEnrichment (C : Type u) [Category.{u} C] : EnrichedCategory SSet.{u} (Lab C) where
  Hom x y := labelNerve (x.obj ⟶ y.obj)
  id x := { app := fun _ ↦ ↾fun _ _ ↦ 𝟙 x.obj, naturality := fun _ _ _ ↦ rfl }
  comp _ _ _ := { app := fun _ ↦ ↾fun p j ↦ p.1 j ≫ p.2 j, naturality := fun _ _ _ ↦ rfl }
  id_comp _ _ := by ext d x; funext j; exact Category.id_comp _
  comp_id _ _ := by ext d x; funext j; exact Category.comp_id _
  assoc _ _ _ _ := by ext d x; funext j; exact Category.assoc _ _ _

/-- Lift an ordinary functor to a strict simplicially enriched functor on `Lab`. -/
def enrichFunctor {C D : Type u} [Category.{u} C] [Category.{u} D] (F : C ⥤ D) :
    EnrichedFunctor SSet.{u} (Lab C) (Lab D) where
  obj x := ⟨F.obj x.obj⟩
  map _ _ := labelMap F.map
  map_id x := by ext d z; funext j; exact F.map_id x.obj
  map_comp _ _ _ := by ext d z; funext j; exact F.map_comp _ _

open scoped Simplicial in
/-- Extract the underlying ordinary functor on 0-simplices of a simplicial functor between `Lab`
enrichments. -/
def underlying {C D : Type u} [Category.{u} C] [Category.{u} D]
    (F : EnrichedFunctor SSet.{u} (Lab C) (Lab D)) : C ⥤ D where
  obj x := (F.obj ⟨x⟩).obj
  map {x y} f := (F.map ⟨x⟩ ⟨y⟩).app (op ⦋0⦌) (fun _ ↦ f) 0
  map_id x :=
    congrFun (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id ⟨x⟩) _) PUnit.unit) 0
  map_comp {x y z} f g :=
    congrFun (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp ⟨x⟩ ⟨y⟩ ⟨z⟩) (op ⦋0⦌))
      ⟨fun _ ↦ f, fun _ ↦ g⟩) 0

/-! ### The commuting square and its four-object resolution -/

/-- The two-element linearly ordered set `{0 ≤ 1}` in universe `u`. -/
inductive IntervalObj : Type u where
  | zero
  | one
  deriving DecidableEq

instance : Preorder IntervalObj.{u} where
  le a b := match a, b with
    | .zero, _ => True
    | .one, .zero => False
    | .one, .one => True
  le_refl a := by cases a <;> trivial
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> trivial

/-- The commuting square `[1] × [1]` as a thin ordinary category. -/
abbrev SquareObj : Type u := IntervalObj.{u} × IntervalObj.{u}

/-- The initial corner `(0, 0)` of the commuting square. -/
abbrev O : SquareObj.{u} := (.zero, .zero)

/-- The middle corner `(1, 0)` of the commuting square. -/
abbrev A : SquareObj.{u} := (.one, .zero)

/-- The middle corner `(0, 1)` of the commuting square. -/
abbrev B : SquareObj.{u} := (.zero, .one)

/-- The terminal corner `(1, 1)` of the commuting square. -/
abbrev T : SquareObj.{u} := (.one, .one)

/-- Objects of the four-object resolution of the commuting square. -/
structure RObj : Type u where
  p : SquareObj.{u}

/-- Morphisms of the four-object resolution: the two paths `O → A → T` and `O → B → T` remain
distinct morphisms `viaA` and `viaB`. -/
inductive Route : RObj.{u} → RObj.{u} → Type u where
  | ident (x) : Route x x
  | oa : Route ⟨O⟩ ⟨A⟩
  | ob : Route ⟨O⟩ ⟨B⟩
  | at' : Route ⟨A⟩ ⟨T⟩
  | bt : Route ⟨B⟩ ⟨T⟩
  | viaA : Route ⟨O⟩ ⟨T⟩
  | viaB : Route ⟨O⟩ ⟨T⟩

/-- Composition in the four-object resolution. -/
def Route.join : {x y z : RObj.{u}} → Route x y → Route y z → Route x z
  | _, _, _, .ident _, g => g
  | _, _, _, f, .ident _ => f
  | _, _, _, .oa, .at' => .viaA
  | _, _, _, .ob, .bt => .viaB

instance : SmallCategory RObj.{u} where
  Hom := Route
  id := Route.ident
  comp := Route.join
  id_comp := by intro x y f; cases f <;> rfl
  comp_id := by intro x y f; cases f <;> rfl
  assoc := by intro x y z w f g h; cases f <;> cases g <;> cases h <;> rfl

/-- Every hom-type of the commuting square is a subsingleton. -/
theorem squareThin {x y : SquareObj.{u}} (f g : x ⟶ y) : f = g :=
  Prod.ext (Subsingleton.elim f.1 g.1) (Subsingleton.elim f.2 g.2)

/-- The canonical projection functor from the four-object resolution onto the commuting square. -/
def project : RObj.{u} ⥤ SquareObj.{u} where
  obj := RObj.p
  map {x y} (f : Route x y) :=
    match f with
    | .ident _ => 𝟙 _
    | .oa => ⟨homOfLE trivial, homOfLE trivial⟩
    | .ob => ⟨homOfLE trivial, homOfLE trivial⟩
    | .at' => ⟨homOfLE trivial, homOfLE trivial⟩
    | .bt => ⟨homOfLE trivial, homOfLE trivial⟩
    | .viaA => ⟨homOfLE trivial, homOfLE trivial⟩
    | .viaB => ⟨homOfLE trivial, homOfLE trivial⟩
  map_id _ := squareThin _ _
  map_comp _ _ := squareThin _ _

/-- The projection functor is full (surjective on every hom-type). -/
theorem projection_full {x y : RObj.{u}} :
    Function.Surjective (project.map (X := x) (Y := y)) := by
  intro f
  rcases x with ⟨⟨x₀, x₁⟩⟩
  rcases y with ⟨⟨y₀, y₁⟩⟩
  have h₀ := leOfHom f.1
  have h₁ := leOfHom f.2
  cases x₀ <;> cases x₁ <;> cases y₀ <;> cases y₁
  all_goals first
    | exact ⟨Route.ident _, squareThin _ _⟩
    | exact ⟨Route.oa, squareThin _ _⟩
    | exact ⟨Route.ob, squareThin _ _⟩
    | exact ⟨Route.at', squareThin _ _⟩
    | exact ⟨Route.bt, squareThin _ _⟩
    | exact ⟨Route.viaA, squareThin _ _⟩
    | exact False.elim h₀
    | exact False.elim h₁

/-- The edge `(0, 0) → (1, 0)` of the commuting square. -/
def oa : O.{u} ⟶ A.{u} := ⟨homOfLE trivial, homOfLE trivial⟩

/-- The edge `(0, 0) → (0, 1)` of the commuting square. -/
def ob : O.{u} ⟶ B.{u} := ⟨homOfLE trivial, homOfLE trivial⟩

/-- The edge `(1, 0) → (1, 1)` of the commuting square. -/
def at' : A.{u} ⟶ T.{u} := ⟨homOfLE trivial, homOfLE trivial⟩

/-- The edge `(0, 1) → (1, 1)` of the commuting square. -/
def bt : B.{u} ⟶ T.{u} := ⟨homOfLE trivial, homOfLE trivial⟩

/-- No ordinary functor `SquareObj ⥤ RObj` can section `project` on objects, because functoriality
would force `viaA = viaB`. -/
theorem noSquareLift (F : SquareObj.{u} ⥤ RObj.{u}) (h : ∀ x, (F.obj x).p = x) : False := by
  have e (x : SquareObj.{u}) : F.obj x = ⟨x⟩ := by
    cases hx : F.obj x with
    | mk y =>
      have hy := h x
      simpa [hx] using congrArg RObj.mk hy
  let S {x y : SquareObj.{u}} (f : x ⟶ y) : (⟨x⟩ : RObj.{u}) ⟶ ⟨y⟩ :=
    eqToHom (e x).symm ≫ F.map f ≫ eqToHom (e y)
  have cmp {x y z : SquareObj.{u}} (f : x ⟶ y) (g : y ⟶ z) :
      S (f ≫ g) = S f ≫ S g := by
    dsimp only [S]
    rw [F.map_comp]
    simp [Category.assoc]
  have hoa : S oa = Route.oa := by
    match (S oa : Route ⟨O⟩ ⟨A⟩) with
    | .oa => rfl
  have hob : S ob = Route.ob := by
    match (S ob : Route ⟨O⟩ ⟨B⟩) with
    | .ob => rfl
  have hat : S at' = Route.at' := by
    match (S at' : Route ⟨A⟩ ⟨T⟩) with
    | .at' => rfl
  have hbt : S bt = Route.bt := by
    match (S bt : Route ⟨B⟩ ⟨T⟩) with
    | .bt => rfl
  have bad := congrArg (fun t : O.{u} ⟶ T.{u} ↦ S t) (squareThin (oa ≫ at') (ob ≫ bt))
  change S (oa ≫ at') = S (ob ≫ bt) at bad
  rw [cmp, cmp, hoa, hob, hat, hbt] at bad
  cases bad

/-- No strict simplicially enriched functor sections `enrichFunctor project`. -/
theorem enriched_no_section
    (F : EnrichedFunctor SSet.{u} (Lab SquareObj.{u}) (Lab RObj.{u}))
    (h : F.comp SSet.{u} (enrichFunctor project) = EnrichedFunctor.id SSet.{u} (Lab SquareObj.{u})) :
    False := by
  apply noSquareLift (underlying F)
  intro x
  exact congrArg (fun (G : EnrichedFunctor SSet.{u} (Lab SquareObj.{u}) (Lab SquareObj.{u})) ↦
    (G.obj ⟨x⟩).obj) h

/-- Every hom map of `enrichFunctor project` has the right lifting property against every
simplicial monomorphism. -/
theorem enriched_hom_rlp (a b : Lab RObj.{u}) {K L : SSet.{u}} (i : K ⟶ L) [Mono i] :
    HasLiftingProperty i ((enrichFunctor project).map a b) :=
  labelMap_lifts_monos (projection_full (x := a.obj) (y := b.obj)) i

/-! ### Explicit product, walking arrow identification, and Bergner lifting -/

instance sqHomSub (x y : SquareObj.{u}) : Subsingleton (x ⟶ y) := ⟨squareThin⟩

theorem thinHomExt {C : Type u} [Category.{u} C] [∀ x y : C, Subsingleton (x ⟶ y)]
    {x y : Lab C} {K : SSet.{u}} (f g : K ⟶ (x ⟶[SSet.{u}] y)) : f = g := by
  ext d z
  funext t
  exact Subsingleton.elim _ _

theorem thinFunctorExt {C D : Type u} [Category.{u} C] [EnrichedCategory SSet.{u} D]
    [∀ x y : C, Subsingleton (x ⟶ y)] {F G : EnrichedFunctor SSet.{u} D (Lab C)}
    (h : ∀ x, F.obj x = G.obj x) : F = G :=
  EnrichedFunctor.ext _ h (fun _ _ ↦ thinHomExt _ _)

/-- The thin simplicially enriched walking interval `[1]`. -/
abbrev Interval : SmallSimplicialCategory.{u} :=
  EnrichedCat.of SSet.{u} (Lab IntervalObj.{u})

/-- The thin simplicially enriched commuting square `[1] × [1]`. -/
abbrev Sq : SmallSimplicialCategory.{u} :=
  EnrichedCat.of SSet.{u} (Lab SquareObj.{u})

/-- First projection from `Sq` to `Interval`. -/
def fst : Sq.{u} ⟶ Interval.{u} :=
  enrichFunctor (CategoryTheory.Prod.fst IntervalObj.{u} IntervalObj.{u})

/-- Second projection from `Sq` to `Interval`. -/
def snd : Sq.{u} ⟶ Interval.{u} :=
  enrichFunctor (CategoryTheory.Prod.snd IntervalObj.{u} IntervalObj.{u})

/-- Universal pairing into `Sq`. -/
def pair {C : SmallSimplicialCategory.{u}} (F G : C ⟶ Interval.{u}) : C ⟶ Sq.{u} where
  obj x := ⟨((F.obj x).obj, (G.obj x).obj)⟩
  map x y :=
    { app := fun d ↦ ↾fun z t ↦ ⟨(F.map x y).app d z t, (G.map x y).app d z t⟩
      naturality := fun _ _ _ ↦ by ext s; funext i; exact squareThin _ _ }
  map_id _ := thinHomExt _ _
  map_comp _ _ _ := thinHomExt _ _

theorem pair_fst {C : SmallSimplicialCategory.{u}} (F G : C ⟶ Interval.{u}) :
    pair F G ≫ fst = F :=
  thinFunctorExt (fun _ ↦ rfl)

theorem pair_snd {C : SmallSimplicialCategory.{u}} (F G : C ⟶ Interval.{u}) :
    pair F G ≫ snd = G :=
  thinFunctorExt (fun _ ↦ rfl)

/-- `Sq` with `fst` and `snd` is a categorical product of `Interval` with itself in
`SmallSimplicialCategory`. -/
def squareIsProduct : IsLimit (BinaryFan.mk fst.{u} snd.{u}) :=
  BinaryFan.isLimitMk (fun c ↦ pair c.fst c.snd)
    (fun c ↦ pair_fst c.fst c.snd) (fun c ↦ pair_snd c.fst c.snd) (by
      intro c m l r
      apply thinFunctorExt
      intro x
      have hl := congrArg (fun (f : c.pt ⟶ Interval.{u}) ↦ (f.obj x).obj) l
      have hr := congrArg (fun (f : c.pt ⟶ Interval.{u}) ↦ (f.obj x).obj) r
      exact congrArg Lab.mk (Prod.ext hl hr))

open HigherToposTheory.EnrichedModel

/-- The object type of the Book's walking arrow on the tensor unit `𝟙_ SSet`. -/
abbrev WObj : Type u := WalkingArrow.Obj.{u} (𝟙_ SSet.{u})

theorem preservesEmpty_tensorRight (X : SSet.{u}) :
    PreservesColimit (Functor.empty.{0} SSet.{u}) (tensorRight X) :=
  preservesColimit_of_natIso _ (BraidedCategory.tensorLeftIsoTensorRight X)

/-- The simplicial enrichment on `WObj` from `EnrichedModel.WalkingArrow`. -/
noncomputable instance wObjEnrichment : EnrichedCategory SSet.{u} WObj.{u} :=
  letI : ∀ X : SSet.{u}, PreservesColimit (Functor.empty.{0} SSet.{u}) (tensorRight X) :=
    preservesEmpty_tensorRight
  WalkingArrow.enrichment (𝟙_ SSet.{u})

/-- The Book's walking arrow on the tensor unit, as an object of `SmallSimplicialCategory`. -/
noncomputable abbrev W : SmallSimplicialCategory.{u} :=
  EnrichedCat.of SSet.{u} WObj.{u}

theorem initialEmpty (d : SimplexCategoryᵒᵖ) : IsEmpty ((⊥_ SSet.{u}).obj d) :=
  (Types.initial_iff_empty _).mp
    ⟨initialIsInitial.isInitialObj ((evaluation _ _).obj d) _⟩

/-- The canonical functor from the Book's walking arrow `W` to `Interval`. -/
noncomputable def wToI : W.{u} ⟶ Interval.{u} :=
  letI : ∀ X : SSet.{u}, PreservesColimit (Functor.empty.{0} SSet.{u}) (tensorRight X) :=
    preservesEmpty_tensorRight
  WalkingArrow.desc (𝟙_ SSet.{u}) ⟨.zero⟩ ⟨.one⟩
    { app := fun _ ↦ ↾fun _ _ ↦ homOfLE trivial
      naturality := fun _ _ _ ↦ rfl }

/-- Object bijection between `IntervalObj` and `WObj`. -/
def labelObj : IntervalObj.{u} → WObj.{u}
  | .zero => .source
  | .one => .target

/-- Hom maps from `Interval` to `W`. -/
noncomputable def iToWMap (x y : IntervalObj.{u}) :
    labelNerve (x ⟶ y) ⟶ (labelObj x ⟶[SSet.{u}] labelObj y) := by
  cases x <;> cases y
  · exact CartesianMonoidalCategory.isTerminalTensorUnit.from _
  · exact CartesianMonoidalCategory.isTerminalTensorUnit.from _
  · exact
      { app := fun _ ↦ ↾fun z ↦ False.elim (leOfHom (z 0))
        naturality := fun _ _ _ ↦ by ext z; exact False.elim (leOfHom (z 0)) }
  · exact CartesianMonoidalCategory.isTerminalTensorUnit.from _

theorem wHomThin (x y : WObj.{u}) (d : SimplexCategoryᵒᵖ) :
    Subsingleton ((x ⟶[SSet.{u}] y).obj d) := by
  cases x <;> cases y
  · exact inferInstanceAs (Subsingleton PUnit.{u + 1})
  · exact inferInstanceAs (Subsingleton PUnit.{u + 1})
  · let := initialEmpty.{u} d
    exact inferInstanceAs (Subsingleton ((⊥_ SSet.{u}).obj d))
  · exact inferInstanceAs (Subsingleton PUnit.{u + 1})

theorem wHomExt {K : SSet.{u}} {x y : WObj.{u}} (f g : K ⟶ (x ⟶[SSet.{u}] y)) : f = g := by
  ext d z
  exact (wHomThin x y d).allEq _ _

/-- The canonical functor from `Interval` to the Book's walking arrow `W`. -/
noncomputable def iToW : Interval.{u} ⟶ W.{u} where
  obj x := labelObj x.obj
  map x y := iToWMap x.obj y.obj
  map_id _ := wHomExt _ _
  map_comp _ _ _ := wHomExt _ _

/-- `Interval` is isomorphic to the Book's walking arrow `W` in `SmallSimplicialCategory`. -/
noncomputable def intervalIso : Interval.{u} ≅ W.{u} where
  hom := iToW
  inv := wToI
  hom_inv_id := thinFunctorExt (fun ⟨x⟩ ↦ by cases x <;> rfl)
  inv_hom_id := EnrichedFunctor.ext _ (fun x ↦ by cases x <;> rfl) (fun _ _ ↦ wHomExt _ _)

/-- `Sq` is isomorphic to the Book's canonical binary product `SimplicialCategoryProduct.obj W W`
compatibly with both projections. -/
noncomputable def squareIsoProduct : Sq.{u} ≅ SimplicialCategoryProduct.obj W.{u} W.{u} where
  hom := SimplicialCategoryProduct.pair (fst ≫ intervalIso.hom) (snd ≫ intervalIso.hom)
  inv := pair (SimplicialCategoryProduct.π₁ W W ≫ intervalIso.inv)
    (SimplicialCategoryProduct.π₂ W W ≫ intervalIso.inv)
  hom_inv_id := by
    apply squareIsProduct.hom_ext
    intro j
    rcases j with ⟨_ | _⟩
    · simp [Category.assoc, pair_fst]
    · simp [Category.assoc, pair_snd]
  inv_hom_id := by
    apply (SimplicialCategoryProduct.isLimit W.{u} W.{u}).hom_ext
    intro j
    rcases j with ⟨_ | _⟩
    · change (pair _ _ ≫ SimplicialCategoryProduct.pair _ _) ≫ SimplicialCategoryProduct.π₁ _ _ =
        𝟙 _ ≫ SimplicialCategoryProduct.π₁ _ _
      rw [Category.assoc, SimplicialCategoryProduct.pair_π₁, ← Category.assoc, pair_fst,
        Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
      rfl
    · change (pair _ _ ≫ SimplicialCategoryProduct.pair _ _) ≫ SimplicialCategoryProduct.π₂ _ _ =
        𝟙 _ ≫ SimplicialCategoryProduct.π₂ _ _
      rw [Category.assoc, SimplicialCategoryProduct.pair_π₂, ← Category.assoc, pair_snd,
        Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
      rfl

theorem squareIsoProduct_hom_π₁ :
    squareIsoProduct.{u}.hom ≫ SimplicialCategoryProduct.π₁ W.{u} W.{u} =
      fst ≫ intervalIso.hom :=
  SimplicialCategoryProduct.pair_π₁ _ _

theorem squareIsoProduct_hom_π₂ :
    squareIsoProduct.{u}.hom ≫ SimplicialCategoryProduct.π₂ W.{u} W.{u} =
      snd ≫ intervalIso.hom :=
  SimplicialCategoryProduct.pair_π₂ _ _

/-- The right class of trivial Bergner fibrations expressed directly as object-surjectivity plus
homwise right lifting against all simplicial monomorphisms. -/
abbrev RightClass {C D : SmallSimplicialCategory.{u}} (P : C ⟶ D) : Prop :=
  Function.Surjective P.obj ∧
    ∀ (x y : C) {K L : SSet.{u}} (i : K ⟶ L) [Mono i], HasLiftingProperty i (P.map x y)

/-- `RightClass` agrees exactly with `JoyalBergner.bergnerGenerators.rlp`. -/
theorem rightClass_iff_bergnerGenerators_rlp {C D : SmallSimplicialCategory.{u}} (P : C ⟶ D) :
    RightClass P ↔ JoyalBergner.bergnerGenerators.{u}.rlp P := by
  rw [JoyalBergner.bergnerGenerators_rlp_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ forall_congr' fun y ↦ ?_
  constructor
  · intro h K L i hi
    let : Mono i := hi
    exact h i
  · intro h K L i hi
    exact h i hi

/-- Objectwise lifting condition against `RightClass`: every functor into the codomain lifts
strictly along every morphism in `RightClass`. -/
abbrev ObjectLift (X : SmallSimplicialCategory.{u}) : Prop :=
  ∀ {C D : SmallSimplicialCategory.{u}} (P : C ⟶ D),
    RightClass P → ∀ (F : X ⟶ D), ∃ G : X ⟶ C, G ≫ P = F

/-- Objectwise lifting against `RightClass` is equivalent to the left lifting property of the
initial map `I ⟶ X` against `JoyalBergner.bergnerGenerators.rlp`. -/
theorem obj_lift_iff_llp {I : SmallSimplicialCategory.{u}} (hI : IsInitial I)
    (X : SmallSimplicialCategory.{u}) :
    ObjectLift X ↔ JoyalBergner.bergnerGenerators.{u}.rlp.llp (hI.to X) := by
  constructor
  · intro h C D P hp
    constructor
    intro a b _
    obtain ⟨g, hg⟩ := h P ((rightClass_iff_bergnerGenerators_rlp P).2 hp) b
    exact ⟨⟨⟨g, hI.hom_ext _ _, hg⟩⟩⟩
  · intro h C D P hp f
    have sq : CommSq (hI.to C) (hI.to X) P f := ⟨hI.hom_ext _ _⟩
    obtain ⟨s⟩ := ((h P ((rightClass_iff_bergnerGenerators_rlp P).1 hp)).sq_hasLift sq).exists_lift
    exact ⟨s.l, s.fac_right⟩

theorem initialMonoToUnit : Mono (initial.to (𝟙_ SSet.{u})) := by
  apply (NatTrans.mono_iff_mono_app _).2
  intro d
  apply (mono_iff_injective _).2
  intro z
  exact (initialEmpty.{u} d).false z |>.elim

/-- The Book's walking arrow `W` lifts strictly against every morphism in `RightClass`. -/
theorem w_lifts : ObjectLift W.{u} := by
  let : ∀ X : SSet.{u}, PreservesColimit (Functor.empty.{0} SSet.{u}) (tensorRight X) :=
    preservesEmpty_tensorRight
  intro C D P hp F
  obtain ⟨x, hx⟩ := hp.1 (F.obj .source)
  obtain ⟨y, hy⟩ := hp.1 (F.obj .target)
  let hxy : (P.obj x ⟶[SSet.{u}] P.obj y) = (F.obj .source ⟶[SSet.{u}] F.obj .target) := by
    rw [hx, hy]
  let f : 𝟙_ SSet.{u} ⟶ (P.obj x ⟶[SSet.{u}] P.obj y) :=
    F.map .source .target ≫ eqToHom hxy.symm
  let := initialMonoToUnit.{u}
  have sq : CommSq (initial.to (x ⟶[SSet.{u}] y)) (initial.to (𝟙_ SSet.{u})) (P.map x y) f :=
    ⟨initialIsInitial.hom_ext _ _⟩
  obtain ⟨r⟩ := ((hp.2 x y (initial.to _)).sq_hasLift sq).exists_lift
  refine ⟨WalkingArrow.desc (𝟙_ SSet.{u}) x y r.l, WalkingArrow.ext _ hx hy ?_⟩
  change (r.l ≫ P.map x y) ≫ eqToHom hxy = _
  rw [r.fac_right]
  change (F.map .source .target ≫ eqToHom hxy.symm) ≫ eqToHom hxy = F.map .source .target
  rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- `Interval` lifts strictly against every morphism in `RightClass`. -/
theorem interval_lifts : ObjectLift Interval.{u} := by
  intro C D P hp F
  obtain ⟨L, h⟩ := w_lifts P hp (intervalIso.inv ≫ F)
  exact ⟨intervalIso.hom ≫ L, by rw [Category.assoc, h, Iso.hom_inv_id_assoc]⟩

/-- The initial map into the Book's walking arrow `W` has the left lifting property against
`JoyalBergner.bergnerGenerators.rlp`. -/
theorem walkingArrow_llp_bergnerGenerators_rlp {I : SmallSimplicialCategory.{u}}
    (hI : IsInitial I) :
    JoyalBergner.bergnerGenerators.{u}.rlp.llp (hI.to W.{u}) :=
  (obj_lift_iff_llp hI W.{u}).1 w_lifts

/-- The initial map into `Interval` has the left lifting property against
`JoyalBergner.bergnerGenerators.rlp`. -/
theorem interval_llp_bergnerGenerators_rlp {I : SmallSimplicialCategory.{u}}
    (hI : IsInitial I) :
    JoyalBergner.bergnerGenerators.{u}.rlp.llp (hI.to Interval.{u}) :=
  (obj_lift_iff_llp hI Interval.{u}).1 interval_lifts

/-! ### The four-object resolution witness and failure of cofibrancy for products -/

/-- The four-object simplicial resolution of the commuting square. -/
abbrev Res : SmallSimplicialCategory.{u} := EnrichedCat.of SSet.{u} (Lab RObj.{u})

/-- The strict enriched projection from `Res` to `Sq`. -/
abbrev resolution : Res.{u} ⟶ Sq.{u} := enrichFunctor project

open scoped Simplicial in
/-- The vertex `viaA` in the long diagonal hom simplicial set of `Res`. -/
def viaAVertex : ((⟨⟨O⟩⟩ : Res.{u}) ⟶[SSet.{u}] ⟨⟨T⟩⟩) _⦋0⦌ :=
  fun _ ↦ Route.viaA

open scoped Simplicial in
/-- The vertex `viaB` in the long diagonal hom simplicial set of `Res`. -/
def viaBVertex : ((⟨⟨O⟩⟩ : Res.{u}) ⟶[SSet.{u}] ⟨⟨T⟩⟩) _⦋0⦌ :=
  fun _ ↦ Route.viaB

open scoped Simplicial in
/-- A 1-simplex in the long diagonal hom simplicial set of `Res` connecting `viaA` to `viaB`. -/
def viaEdge : ((⟨⟨O⟩⟩ : Res.{u}) ⟶[SSet.{u}] ⟨⟨T⟩⟩) _⦋1⦌ :=
  fun i ↦ if i = 0 then Route.viaA else Route.viaB

/-- The two composite vertices `viaA` and `viaB` are distinct 0-simplices in `Res`. -/
theorem viaAVertex_ne_viaBVertex : viaAVertex.{u} ≠ viaBVertex.{u} := by
  intro h
  have h0 := congrFun h 0
  cases h0

/-- The source face (`δ 1`) of `viaEdge` is `viaAVertex`. -/
theorem viaEdge_δ1 :
    ((⟨⟨O⟩⟩ : Res.{u}) ⟶[SSet.{u}] ⟨⟨T⟩⟩).δ 1 viaEdge = viaAVertex.{u} := by
  funext i
  fin_cases i
  rfl

/-- The target face (`δ 0`) of `viaEdge` is `viaBVertex`. -/
theorem viaEdge_δ0 :
    ((⟨⟨O⟩⟩ : Res.{u}) ⟶[SSet.{u}] ⟨⟨T⟩⟩).δ 0 viaEdge = viaBVertex.{u} := by
  funext i
  fin_cases i
  rfl

open scoped Simplicial in
/-- `resolution` identifies `viaAVertex` and `viaBVertex` in the commuting square `Sq`. -/
theorem resolution_map_viaAVertex_eq_viaBVertex :
    (resolution.{u}.map ⟨⟨O⟩⟩ ⟨⟨T⟩⟩).app (op ⦋0⦌) viaAVertex =
      (resolution.{u}.map ⟨⟨O⟩⟩ ⟨⟨T⟩⟩).app (op ⦋0⦌) viaBVertex := by
  funext _
  exact squareThin _ _

/-- `resolution` belongs to `RightClass`. -/
theorem resolution_right : RightClass resolution.{u} :=
  ⟨fun ⟨z⟩ ↦ ⟨⟨⟨z⟩⟩, rfl⟩, fun x y {_ _} i _ ↦ enriched_hom_rlp x y i⟩

/-- `resolution` lies in `JoyalBergner.bergnerGenerators.rlp`. -/
theorem resolution_mem_bergnerGenerators_rlp :
    JoyalBergner.bergnerGenerators.{u}.rlp resolution.{u} :=
  (rightClass_iff_bergnerGenerators_rlp resolution.{u}).1 resolution_right

/-- In particular, `resolution` is a Bergner weak equivalence. -/
theorem resolution_mem_bergnerWeakEquivalences :
    JoyalBergner.bergnerWeakEquivalences.{u} resolution.{u} :=
  JoyalBergner.bergnerGenerators_rlp_le_weakEquivalences _ resolution_mem_bergnerGenerators_rlp

/-- `Sq` does not lift against `RightClass`. -/
theorem square_not_lifts : ¬ ObjectLift Sq.{u} := by
  intro h
  obtain ⟨F, hF⟩ := h resolution resolution_right (𝟙 Sq.{u})
  exact enriched_no_section F hF

/-- The initial map into `Sq` fails to have the left lifting property against
`JoyalBergner.bergnerGenerators.rlp`. -/
theorem square_not_llp_bergnerGenerators_rlp {I : SmallSimplicialCategory.{u}}
    (hI : IsInitial I) :
    ¬ JoyalBergner.bergnerGenerators.{u}.rlp.llp (hI.to Sq.{u}) :=
  fun h ↦ square_not_lifts ((obj_lift_iff_llp hI Sq.{u}).2 h)

/-- Transport of `ObjectLift` along an isomorphism in `SmallSimplicialCategory`. -/
theorem objectLift_of_iso {X Y : SmallSimplicialCategory.{u}} (e : X ≅ Y) (h : ObjectLift X) :
    ObjectLift Y := by
  intro C D P hp F
  obtain ⟨L, hL⟩ := h P hp (e.hom ≫ F)
  exact ⟨e.inv ≫ L, by rw [Category.assoc, hL, Iso.inv_hom_id_assoc]⟩

/-- Any categorical binary product of the Book's walking arrow `W` with itself fails to have the
left lifting property against `JoyalBergner.bergnerGenerators.rlp`. -/
theorem not_llp_bergnerGenerators_rlp_of_isProduct {I P : SmallSimplicialCategory.{u}}
    (hI : IsInitial I) {p₁ : P ⟶ W.{u}} {p₂ : P ⟶ W.{u}}
    (hP : IsLimit (BinaryFan.mk p₁ p₂)) :
    ¬ JoyalBergner.bergnerGenerators.{u}.rlp.llp (hI.to P) := by
  intro h
  have hLift : ObjectLift P := (obj_lift_iff_llp hI P).2 h
  let e : P ≅ SimplicialCategoryProduct.obj W.{u} W.{u} :=
    IsLimit.conePointUniqueUpToIso hP (SimplicialCategoryProduct.isLimit W.{u} W.{u})
  exact square_not_lifts (objectLift_of_iso (e ≪≫ squareIsoProduct.symm) hLift)

/-- The Book's canonical binary product `SimplicialCategoryProduct.obj W W` fails to have the left
lifting property against `JoyalBergner.bergnerGenerators.rlp`. -/
theorem walkingArrowProduct_not_llp_bergnerGenerators_rlp {I : SmallSimplicialCategory.{u}}
    (hI : IsInitial I) :
    ¬ JoyalBergner.bergnerGenerators.{u}.rlp.llp
      (hI.to (SimplicialCategoryProduct.obj W.{u} W.{u})) :=
  not_llp_bergnerGenerators_rlp_of_isProduct hI (SimplicialCategoryProduct.isLimit W.{u} W.{u})

/-! ### Consequences in any model structure realizing the Bergner cofibrations -/

section Model

variable [ModelCategory SmallSimplicialCategory.{u}]

/-- In any model structure on `SmallSimplicialCategory` whose cofibrations are the weak saturation
of `JoyalBergner.bergnerGenerators`, the walking arrow `W` is cofibrant. -/
theorem walkingArrow_isCofibrant
    (hC : cofibrations SmallSimplicialCategory.{u} =
      weakSaturation.{u} JoyalBergner.bergnerGenerators) :
    IsCofibrant W.{u} := by
  apply (isCofibrant_iff_of_isInitial (JoyalBergner.realizedBoundaryZeroIsInitial.to W.{u})
    JoyalBergner.realizedBoundaryZeroIsInitial).2
  rw [cofibration_iff, ← trivialFibrations_llp,
    JoyalBergner.trivialFibrations_eq_generating_rlp hC]
  exact walkingArrow_llp_bergnerGenerators_rlp JoyalBergner.realizedBoundaryZeroIsInitial

/-- In any model structure on `SmallSimplicialCategory` whose cofibrations are the weak saturation
of `JoyalBergner.bergnerGenerators`, no binary product of `W` with itself is cofibrant. -/
theorem not_isCofibrant_of_isProduct
    (hC : cofibrations SmallSimplicialCategory.{u} =
      weakSaturation.{u} JoyalBergner.bergnerGenerators)
    {P : SmallSimplicialCategory.{u}} {p₁ : P ⟶ W.{u}} {p₂ : P ⟶ W.{u}}
    (hP : IsLimit (BinaryFan.mk p₁ p₂)) :
    ¬ IsCofibrant P := by
  intro h
  have hc : cofibrations SmallSimplicialCategory.{u}
      (JoyalBergner.realizedBoundaryZeroIsInitial.to P) :=
    (cofibration_iff _).1 ((isCofibrant_iff_of_isInitial
      (JoyalBergner.realizedBoundaryZeroIsInitial.to P)
      JoyalBergner.realizedBoundaryZeroIsInitial).1 h)
  rw [← trivialFibrations_llp, JoyalBergner.trivialFibrations_eq_generating_rlp hC] at hc
  exact not_llp_bergnerGenerators_rlp_of_isProduct
    JoyalBergner.realizedBoundaryZeroIsInitial hP hc

/-- In any model structure realizing the Bergner cofibrations, the Book's canonical product
`SimplicialCategoryProduct.obj W W` is not cofibrant. -/
theorem walkingArrowProduct_not_isCofibrant
    (hC : cofibrations SmallSimplicialCategory.{u} =
      weakSaturation.{u} JoyalBergner.bergnerGenerators) :
    ¬ IsCofibrant (SimplicialCategoryProduct.obj W.{u} W.{u}) :=
  not_isCofibrant_of_isProduct hC (SimplicialCategoryProduct.isLimit W.{u} W.{u})

/-- Simplicial-enrichment witness for HTT Remark 1.2.7.1: in any model structure on
`SmallSimplicialCategory` realizing the Bergner cofibrations, the walking arrow `W` is cofibrant
while its categorical product `SimplicialCategoryProduct.obj W W` is not cofibrant. -/
theorem walkingArrow_cofibrant_and_product_not_cofibrant
    (hC : cofibrations SmallSimplicialCategory.{u} =
      weakSaturation.{u} JoyalBergner.bergnerGenerators) :
    IsCofibrant W.{u} ∧ ¬ IsCofibrant (SimplicialCategoryProduct.obj W.{u} W.{u}) :=
  ⟨walkingArrow_isCofibrant hC, walkingArrowProduct_not_isCofibrant hC⟩

end Model

end HigherToposTheory.WalkingArrowProduct
