module

public import Examples.StrictChunkIncomingCore
public import Mathlib.CategoryTheory.Sigma.Basic

/-!
# Enriched assembly of incoming fans (Hub #3400)

For [HTT A.3.4.1(b)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=903), fix the
index type of the fan (possibly empty). The coproduct is the disjoint union with the
summandwise action. Restriction to each summand detects **equality** of functors, even
for nonthin test categories in the projective lifting problem. On mapping groupoids we
assemble a family of strictly equivariant squares sharing a target map into one square.
Thinness makes all equations on transformations automatic once their boundaries agree.

The middle construction uses a fixed arity system. Its unequal-component condition still
requires the gap for each input. We do not identify a model structure or a coherent nerve.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor

namespace HigherToposTheory.Examples.UnequalComponents.Padding.Incoming

noncomputable section

universe u v w

structure Fan (I : Type u) where
  X : I → Type u
  Y : Type u
  [catX : ∀ i, SmallCategory (X i)]
  [catY : SmallCategory Y]
  [thinX : ∀ i, Quiver.IsThin (X i)]
  [thinY : Quiver.IsThin Y]
  F : ∀ i, X i ⥤ Y
  A : ∀ i, X i ⥤ X i
  B : Y ⥤ Y
  aa : ∀ i, A i ⋙ A i = 𝟭 _
  bb : B ⋙ B = 𝟭 _
  comm : ∀ i, A i ⋙ F i = F i ⋙ B
  p : Y → Bool
  surj : Function.Surjective p
  hc : ∀ i j : Y, Nonempty (i ⟶ j) ↔ p i = p j
  unequal : Unequal p

attribute [instance] Fan.catX Fan.catY Fan.thinX Fan.thinY

namespace Fan

variable {I : Type u} (d e k : Fan I) (R : Arities.{u})

abbrev SumX := Σ i, d.X i

instance sumThin : Quiver.IsThin d.SumX := by
  intro x y
  constructor
  intro f g
  cases f with
  | mk f =>
    cases g with
    | mk g => rw [Subsingleton.elim f g]

def insert (i : I) : d.X i ⥤ d.SumX := Sigma.incl i

theorem sum_ext {K : Type u} [Category.{v} K] {U V : d.SumX ⥤ K}
    (h : ∀ i, d.insert i ⋙ U = d.insert i ⋙ V) : U = V := by
  refine CategoryTheory.Functor.hext (fun x ↦ congr_obj (h x.1) x.2) ?_
  rintro ⟨i, x⟩ ⟨_, y⟩ ⟨f⟩
  change HEq ((d.insert i ⋙ U).map f) ((d.insert i ⋙ V).map f)
  rw [h i]

def input : Input where
  X := d.SumX
  Y := d.Y
  F := Sigma.desc d.F
  A := Sigma.Functor.sigma d.A
  B := d.B
  aa := d.sum_ext fun i ↦ congrArg (· ⋙ d.insert i) (d.aa i)
  bb := d.bb
  comm := d.sum_ext d.comm
  p := d.p
  surj := d.surj
  hc := d.hc
  unequal := d.unequal

theorem insert_action (i : I) : d.insert i ⋙ d.input.A = d.A i ⋙ d.insert i := rfl

theorem insert_input (i : I) : d.insert i ⋙ d.input.F = d.F i := rfl

/-- Strict coproduct in the presence of the action. The target need not be thin. -/
theorem desc_unique {K : Type u} [Category.{v} K] (C : K ⥤ K) (U : ∀ i, d.X i ⥤ K)
    (hu : ∀ i, d.A i ⋙ U i = U i ⋙ C) :
    ∃! T : d.SumX ⥤ K, d.input.A ⋙ T = T ⋙ C ∧ ∀ i, d.insert i ⋙ T = U i := by
  refine ⟨Sigma.desc U, ⟨d.sum_ext hu, fun _ ↦ rfl⟩, ?_⟩
  exact fun _ h ↦ d.sum_ext h.2

/-- Enriched 2-cell universal property of the coproduct: natural isomorphisms out of
`SumX` into an arbitrary target category are uniquely assembled via `Sigma.natIso`. -/
theorem natIso_unique {K : Type u} [Category.{v} K] {S T : d.SumX ⥤ K}
    (α : ∀ i, d.insert i ⋙ S ≅ d.insert i ⋙ T) :
    ∃! η : S ≅ T, ∀ i, isoWhiskerLeft (d.insert i) η = α i := by
  refine ⟨Sigma.natIso α, fun _ ↦ ?_, fun η hη ↦ ?_⟩
  · apply Iso.ext; apply NatTrans.ext; funext _; rfl
  · apply Iso.ext; apply NatTrans.ext; funext ⟨i, x⟩
    exact congrArg (fun β : d.insert i ⋙ S ≅ d.insert i ⋙ T ↦ β.hom.app x) (hη i)

/-- Strict equivariance of a 2-cell out of `SumX` is detected summand by summand,
without assuming thinness of the target category. -/
theorem natIso_equivariant {K : Type u} [Category.{v} K] (C : K ⥤ K) {S T : d.SumX ⥤ K}
    (hs : d.input.A ⋙ S = S ⋙ C) (ht : d.input.A ⋙ T = T ⋙ C) (η : S ≅ T) :
    (∀ z, η.hom.app (d.input.A.obj z) ≫ eqToHom (congr_obj ht z) =
        eqToHom (congr_obj hs z) ≫ C.map (η.hom.app z)) ↔
      ∀ i x, (isoWhiskerLeft (d.insert i) η).hom.app ((d.A i).obj x) ≫
          eqToHom (congr_obj (congrArg (d.insert i ⋙ ·) ht) x) =
        eqToHom (congr_obj (congrArg (d.insert i ⋙ ·) hs) x) ≫
          C.map ((isoWhiskerLeft (d.insert i) η).hom.app x) :=
  ⟨fun h i x ↦ h ⟨i, x⟩, fun h ⟨i, x⟩ ↦ h i x⟩

def leg (i : I) : d.X i ⥤ d.input.Z R := d.insert i ⋙ d.input.incl R

theorem factors :
    (∀ i, d.leg R i ⋙ d.input.proj R = d.F i) ∧
    Function.Injective (d.input.incl R).obj ∧ Function.Surjective (d.input.proj R).obj ∧
    Nonempty (d.input.proj R).FullyFaithful := by
  obtain ⟨h, rest⟩ := factorization (R := R) d.input.data d.hc d.input.F (fun _ ↦ rfl)
  exact ⟨fun i ↦ congrArg (d.insert i ⋙ ·) h, rest⟩

theorem actions :
    rotate (R := R) d.input.data ⋙ rotate d.input.data = 𝟭 _ ∧
    (∀ i, d.A i ⋙ d.leg R i = d.leg R i ⋙ rotate d.input.data) ∧
    rotate d.input.data ⋙ d.input.proj R = d.input.proj R ⋙ d.B :=
  ⟨rotate_sq _, fun i ↦ congrArg (d.insert i ⋙ ·)
    (inclusion_equivariant d.input.data d.hc d.input.F (fun _ ↦ rfl) d.input.A (fun _ ↦ rfl)),
    projection_equivariant d.input.data d.hc d.B (fun _ ↦ rfl)⟩

/-- The top map and the commuting squares are supplied summand by summand. -/
theorem lift {K L : Type u} [Category.{v} K] [Category.{w} L]
    (C : K ⥤ K) (cc : C ⋙ C = 𝟭 K) (M : L ⥤ L)
    (Q : K ⥤ L) [Q.Full] [Q.Faithful] (surj : Function.Surjective Q.obj) (eq : C ⋙ Q = Q ⋙ M)
    (U : ∀ i, d.X i ⥤ K) (V : d.input.Z R ⥤ L)
    (hu : ∀ i, d.A i ⋙ U i = U i ⋙ C) (hv : rotate d.input.data ⋙ V = V ⋙ M)
    (sq : ∀ i, U i ⋙ Q = d.leg R i ⋙ V) :
    ∃ T : d.input.Z R ⥤ K, (∀ i, d.leg R i ⋙ T = U i) ∧ T ⋙ Q = V ∧
      rotate d.input.data ⋙ T = T ⋙ C := by
  obtain ⟨T, ht, hq, he⟩ := projective_lift d.input.data d.hc d.input.F (fun _ ↦ rfl)
    d.input.A (fun _ ↦ rfl) C cc M Q surj eq (Sigma.desc U) V (d.sum_ext hu) hv (d.sum_ext sq)
  exact ⟨T, fun i ↦ congrArg (d.insert i ⋙ ·) ht, hq, he⟩

/-- Strict maps of fans; in particular there is just one map at the vertex. -/
structure Maps where
  S : ∀ i, d.X i ⥤ e.X i
  T : d.Y ⥤ e.Y
  square : ∀ i, d.F i ⋙ T = S i ⋙ e.F i
  source : ∀ i, d.A i ⋙ S i = S i ⋙ e.A i
  target : d.B ⋙ T = T ⋙ e.B

instance mapsGroupoid : Groupoid (Maps d e) where
  Hom s t := (∀ i, s.S i ≅ t.S i) × (s.T ≅ t.T)
  id _ := (fun _ ↦ Iso.refl _, Iso.refl _)
  comp a b := (fun i ↦ a.1 i ≪≫ b.1 i, a.2 ≪≫ b.2)
  inv a := (fun i ↦ (a.1 i).symm, a.2.symm)
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _
  inv_comp _ := Subsingleton.elim _ _
  comp_inv _ := Subsingleton.elim _ _

instance mapsThin : Quiver.IsThin (Maps d e) := fun s t ↦
  inferInstanceAs (Subsingleton ((∀ i, s.S i ≅ t.S i) × (s.T ≅ t.T)))

def sources (i : I) : Maps d e ⥤ Core (d.X i ⥤ e.X i) where
  obj s := ⟨s.S i⟩
  map a := ⟨a.1 i⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def targets : Maps d e ⥤ Core (d.Y ⥤ e.Y) where
  obj s := ⟨s.T⟩
  map a := ⟨a.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem constraints :
    (∀ i, targets d e ⋙ ((whiskeringLeft _ _ _).obj (d.F i)).core =
      sources d e i ⋙ ((whiskeringRight _ _ _).obj (e.F i)).core) ∧
    (∀ i, sources d e i ⋙ ((whiskeringLeft _ _ _).obj (d.A i)).core =
      sources d e i ⋙ ((whiskeringRight _ _ _).obj (e.A i)).core) ∧
    targets d e ⋙ ((whiskeringLeft _ _ _).obj d.B).core =
      targets d e ⋙ ((whiskeringRight _ _ _).obj e.B).core :=
  ⟨fun i ↦ Input.core_ext (fun s ↦ s.square i), fun i ↦ Input.core_ext (fun s ↦ s.source i),
    Input.core_ext (fun s ↦ s.target)⟩

variable {d e k}

def Maps.unit (d : Fan I) : Maps d d := ⟨fun _ ↦ 𝟭 _, 𝟭 _, fun _ ↦ rfl, fun _ ↦ rfl, rfl⟩

def Maps.paste (s : Maps d e) (t : Maps e k) : Maps d k where
  S i := s.S i ⋙ t.S i
  T := s.T ⋙ t.T
  square i := (congrArg (· ⋙ t.T) (s.square i)).trans (congrArg (s.S i ⋙ ·) (t.square i))
  source i := (congrArg (· ⋙ t.S i) (s.source i)).trans (congrArg (s.S i ⋙ ·) (t.source i))
  target := (congrArg (· ⋙ t.T) s.target).trans (congrArg (s.T ⋙ ·) t.target)

def Maps.squareMap (s : Maps d e) : Input.Maps d.input e.input where
  S := Sigma.Functor.sigma s.S
  T := s.T
  square := d.sum_ext s.square
  source := d.sum_ext fun i ↦ congrArg (· ⋙ e.insert i) (s.source i)
  target := s.target

variable (d e k)

def pasting : Maps d e × Maps e k ⥤ Maps d k where
  obj p := p.1.paste p.2
  map a := (fun i ↦ NatIso.hcomp (a.1.1 i) (a.2.1 i), NatIso.hcomp a.1.2 a.2.2)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

def assembly : Maps d e ⥤ Input.Maps d.input e.input where
  obj s := s.squareMap
  map a := (⟨Sigma.natTrans.sigma (fun i ↦ (a.1 i).hom),
    Sigma.natTrans.sigma (fun i ↦ (a.1 i).inv), Subsingleton.elim _ _, Subsingleton.elim _ _⟩, a.2)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

theorem Maps.ext {s t : Maps d e} (h : s.S = t.S) (k : s.T = t.T) : s = t := by
  cases s; cases t; cases h; cases k; rfl

theorem assembly_injective : Function.Injective (assembly d e).obj := by
  intro s t h
  have hs : Sigma.Functor.sigma s.S = Sigma.Functor.sigma t.S := congrArg Input.Maps.S h
  refine Maps.ext d e (funext fun i ↦ ?_) (congrArg Input.Maps.T h)
  have hi : s.S i ⋙ Sigma.incl i = t.S i ⋙ Sigma.incl i := congrArg (d.insert i ⋙ ·) hs
  exact cancel_on_arrows (Sigma.incl i)
    (fun x ↦ eq_of_heq (Sigma.mk.inj (congr_obj hi x)).2) hi

def assemblyFF : (assembly d e).FullyFaithful where
  preimage {_ _} a :=
    (fun i ↦ NatIso.ofComponents
      (fun x ↦
        { hom := (Sigma.incl i).preimage (a.1.hom.app ⟨i, x⟩)
          inv := (Sigma.incl i).preimage (a.1.inv.app ⟨i, x⟩)
          hom_inv_id := Subsingleton.elim _ _
          inv_hom_id := Subsingleton.elim _ _ })
      (fun _ ↦ Subsingleton.elim _ _),
     a.2)
  map_preimage _ := Subsingleton.elim _ _
  preimage_map _ := Subsingleton.elim _ _

theorem assembly_legs :
    (∀ i, assembly d e ⋙ Input.sources d.input e.input ⋙
        ((whiskeringLeft _ _ _).obj (d.insert i)).core =
      sources d e i ⋙ ((whiskeringRight _ _ _).obj (e.insert i)).core) ∧
    assembly d e ⋙ Input.targets d.input e.input = targets d e :=
  ⟨fun _ ↦ Input.core_ext (fun _ ↦ rfl), rfl⟩

private theorem square_ext {s t : Input.Maps d.input e.input} (h : s.S = t.S) (k : s.T = t.T) :
    s = t := by
  cases s; cases t; cases h; cases k; rfl

theorem assembly_unit : (assembly d d).obj (Maps.unit d) = Input.Maps.unit d.input :=
  square_ext d d (d.sum_ext fun _ ↦ rfl) rfl

theorem assembly_comp :
    ((assembly d e).prod (assembly e k)) ⋙ Input.pasting d.input e.input k.input =
      pasting d e k ⋙ assembly d k := by
  refine CategoryTheory.Functor.ext ?_ (fun _ _ _ ↦ Subsingleton.elim _ _)
  rintro ⟨s, t⟩
  exact square_ext d k (d.sum_ext fun _ ↦ rfl) rfl

/-- Functor on mapping groupoids for the middle of the factorization. -/
def onCore : Maps d e ⥤ Core (d.input.Z R ⥤ e.input.Z R) :=
  assembly d e ⋙ Input.onCore R d.input e.input

theorem onCore_unit : (onCore d d R).obj (Maps.unit d) = ⟨𝟭 _⟩ :=
  (congrArg (Input.onCore R d.input d.input).obj (assembly_unit d)).trans
    (Input.onCore_unit R d.input)

theorem onCore_comp :
    ((onCore d e R).prod (onCore e k R)) ⋙ Input.horizontal R d.input e.input k.input =
      pasting d e k ⋙ onCore d k R := by
  exact (congrArg (((assembly d e).prod (assembly e k)) ⋙ ·)
    (Input.onCore_comp R d.input e.input k.input)).trans
    (congrArg (· ⋙ Input.onCore R d.input k.input) (assembly_comp d e k))

theorem onCore_equivariant :
    onCore d e R ⋙ ((whiskeringLeft _ _ _).obj (rotate d.input.data)).core =
      onCore d e R ⋙ ((whiskeringRight _ _ _).obj (rotate e.input.data)).core :=
  congrArg (assembly d e ⋙ ·) (Input.onCore_equivariant R d.input e.input)

theorem onCore_legs :
    (∀ i, onCore d e R ⋙ ((whiskeringLeft _ _ _).obj (d.leg R i)).core =
      sources d e i ⋙ ((whiskeringRight _ _ _).obj (e.leg R i)).core) ∧
    targets d e ⋙ ((whiskeringLeft _ _ _).obj (d.input.proj R)).core =
      onCore d e R ⋙ ((whiskeringRight _ _ _).obj (e.input.proj R)).core := by
  obtain ⟨h, q⟩ := Input.onCore_legs R d.input e.input
  refine ⟨fun i ↦ Input.core_ext (fun s ↦ ?_), congrArg (assembly d e ⋙ ·) q⟩
  exact congrArg (fun f ↦ d.insert i ⋙ f.of) (congr_obj h s.squareMap)

def onNerve : nerve (Maps d e) ⟶ nerve (Core (d.input.Z R ⥤ e.input.Z R)) :=
  nerveMap (onCore d e R)

theorem onNerve_unit (n : SimplexCategoryᵒᵖ) :
    (onNerve d d R).app n ((CategoryTheory.Functor.const _).obj (Maps.unit d)) =
      (CategoryTheory.Functor.const _).obj ⟨𝟭 _⟩ := by
  rw [← onCore_unit d R]
  exact CategoryTheory.Functor.ext (fun _ ↦ rfl)
    (fun _ _ _ ↦ Core.hom_ext (Subsingleton.elim _ _))

theorem onNerve_comp (n : SimplexCategoryᵒᵖ) (x : (nerve (Maps d e)).obj n)
    (y : (nerve (Maps e k)).obj n) :
    (nerveMap (Input.horizontal R d.input e.input k.input)).app n
        (((onNerve d e R).app n x).prod' ((onNerve e k R).app n y)) =
      (onNerve d k R).app n ((nerveMap (pasting d e k)).app n (x.prod' y)) :=
  congrArg (fun F ↦ (nerveMap F).app n (x.prod' y)) (onCore_comp d e k R)

theorem onNerve_equivariant :
    onNerve d e R ≫ nerveMap ((whiskeringLeft _ _ _).obj (rotate d.input.data)).core =
      onNerve d e R ≫ nerveMap ((whiskeringRight _ _ _).obj (rotate e.input.data)).core :=
  congrArg nerveMap (onCore_equivariant d e R)

theorem onNerve_legs :
    (∀ i, onNerve d e R ≫ nerveMap ((whiskeringLeft _ _ _).obj (d.leg R i)).core =
      nerveMap (sources d e i) ≫ nerveMap ((whiskeringRight _ _ _).obj (e.leg R i)).core) ∧
    nerveMap (targets d e) ≫ nerveMap ((whiskeringLeft _ _ _).obj (d.input.proj R)).core =
      onNerve d e R ≫ nerveMap ((whiskeringRight _ _ _).obj (e.input.proj R)).core :=
  ⟨fun i ↦ congrArg nerveMap ((onCore_legs d e R).1 i),
    congrArg nerveMap (onCore_legs d e R).2⟩

/-- With the arity gap the left legs are again a fan with an unequal-component
center. Neither the legs nor the action depends on the witness of the gap. -/
def factored {large : Bool} (gap : Gap R (middle d.input.data) (!large) large) : Fan I where
  X := d.X
  Y := d.input.Z R
  F := d.leg R
  A := d.A
  B := rotate d.input.data
  aa := d.aa
  bb := (d.actions R).1
  comm := (d.actions R).2.1
  p := color
  surj := (in_chunk d.input.data d.surj (large := large) gap).1
  hc _ _ := ⟨fun ⟨a⟩ ↦ a.down.down, fun h ↦ ⟨⟨⟨h⟩⟩⟩⟩
  unequal := (in_chunk d.input.data d.surj (large := large) gap).2

def projectionMap {large : Bool} (gap : Gap R (middle d.input.data) (!large) large) :
    Maps (d.factored R gap) d where
  S _ := 𝟭 _
  T := d.input.proj R
  square := (d.factors R).1
  source _ := rfl
  target := (d.actions R).2.2

section Factored

variable {a b c : Bool} (gd : Gap R (middle d.input.data) (!a) a)
  (ge : Gap R (middle e.input.data) (!b) b) (gk : Gap R (middle k.input.data) (!c) c)

/-- The map on the middle actually lands in the mapping groupoid of fans with the
new centers. The gaps at the two ends may be witnessed by different colors. -/
def factoredMaps : Maps d e ⥤ Maps (d.factored R gd) (e.factored R ge) where
  obj s := {
    S := s.S
    T := ((onCore d e R).obj s).of
    square i := congrArg Core.of (congr_obj ((onCore_legs d e R).1 i) s)
    source := s.source
    target := congrArg Core.of (congr_obj (onCore_equivariant d e R) s) }
  map f := (f.1, ((onCore d e R).map f).iso)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

theorem factoredMaps_unit :
    (factoredMaps d d R gd gd).obj (Maps.unit d) = Maps.unit (d.factored R gd) :=
  Maps.ext _ _ rfl (congrArg Core.of (onCore_unit d R))

theorem factoredMaps_comp :
    ((factoredMaps d e R gd ge).prod (factoredMaps e k R ge gk)) ⋙ pasting _ _ _ =
      pasting d e k ⋙ factoredMaps d k R gd gk := by
  refine CategoryTheory.Functor.ext ?_ (fun _ _ _ ↦ Subsingleton.elim _ _)
  exact fun p ↦ Maps.ext _ _ rfl (congrArg Core.of (congr_obj (onCore_comp d e k R) p))

/-- Pasting the projection before or after changing the fan gives strictly the
same functor on mapping groupoids, hence the same simplicial map on their nerves. -/
theorem projection_natural :
    ((factoredMaps d e R gd ge).prod'
        ((CategoryTheory.Functor.const _).obj (e.projectionMap R ge))) ⋙ pasting _ _ _ =
      (((CategoryTheory.Functor.const _).obj (d.projectionMap R gd)).prod' (𝟭 (Maps d e))) ⋙
        pasting _ _ _ := by
  refine CategoryTheory.Functor.ext ?_ (fun _ _ _ ↦ Subsingleton.elim _ _)
  exact fun s ↦ Maps.ext _ _ rfl (congrArg Core.of (congr_obj (onCore_legs d e R).2.symm s))

end Factored

section Moving

open W Opposite
open scoped Simplicial

/-- Two distinct maps with the same moving action at all three objects. -/
def movingFan : Fan Bool where
  X _ := W
  Y := W
  F b := if b then moving else 𝟭 W
  A _ := moving
  B := moving
  aa _ := moving_sq
  bb := moving_sq
  comm b := by cases b <;> rfl
  p := component
  surj b := ⟨rep b, component_rep b⟩
  hc := moving_homs
  unequal := UnequalComponents.unequal

def movingMap : Maps movingFan movingFan where
  S _ := moving
  T := moving
  square i := (movingFan.comm i).symm
  source _ := rfl
  target := rfl

def movingEdge : movingMap ⟶ Maps.unit movingFan :=
  let i : moving ≅ 𝟭 W := comparison (fun x ↦ ⟨component_move x⟩)
  (fun _ ↦ i, i)

def movingFanGap : Gap finiteArities (middle movingFan.input.data) false true := by
  refine finiteGap true
    [.inl (.inl ⟨false, single⟩), .inl (.inl ⟨false, pair false⟩), .inl (.inl ⟨false, pair true⟩),
     .inl (.inl ⟨true, single⟩), .inl (.inl ⟨true, pair false⟩), .inl (.inl ⟨true, pair true⟩),
     .inl (.inr (false, single)), .inl (.inr (false, pair false)), .inl (.inr (false, pair true)),
     .inl (.inr (true, single)), .inl (.inr (true, pair false)), .inl (.inr (true, pair true)),
     .inr single, .inr (pair false), .inr (pair true)] ?_ ?_
    [pair false, pair true] [single] ?_ ?_ ?_ (by decide)
  · simp [middle, input, SumX, movingFan, List.nodup_cons]
  · rintro ((⟨(_ | _), (_ | (_ | _))⟩ | ⟨(_ | _), (_ | (_ | _))⟩) | (_ | (_ | _))) <;> simp
  · simp [middle, input, movingFan, List.nodup_cons]
  · intro x hx
    cases x with
    | single => cases hx with | tail _ h => cases h with | tail _ k => cases k
    | pair => rfl
  · rintro (_ | i) h
    · exact List.mem_cons_self
    · cases h

/-- Evaluate the image edge on a new copy over the second leg. Even after
projection its endpoints are distinct objects of W. -/
example :
    let z := (realize movingFanGap false (.inl ⟨true, pair false⟩) rfl (blank _ _ _)).val
    let edge := (onNerve movingFan movingFan finiteArities).app (op ⦋1⦌)
      (ComposableArrows.mk₁ movingEdge)
    let eval (f : Core (movingFan.input.Z finiteArities ⥤ movingFan.input.Z finiteArities)) :=
      (movingFan.projectionMap finiteArities (large := true) movingFanGap).T.obj (f.of.obj z)
    eval edge.left = pair false ∧ eval edge.right = pair true := by
  intro z edge eval
  have h := projection_natural movingFan movingFan finiteArities (a := true) (b := true)
    movingFanGap movingFanGap
  exact ⟨congrArg (fun m ↦ m.T.obj z) (congr_obj h movingMap),
    congrArg (fun m ↦ m.T.obj z) (congr_obj h (Maps.unit movingFan))⟩

/-- Test against the actual fully faithful surjection. The two prescribed
restrictions force the diagonal to separate the two summands. -/
example :
    let d := movingFan
    let Z := d.input.Z finiteArities
    ∃ T : Z ⥤ Z, rotate d.input.data ⋙ T = T ⋙ rotate d.input.data ∧
      T.obj ((d.leg finiteArities false).obj (pair false)) ≠
      T.obj ((d.leg finiteArities true).obj (pair false)) := by
  intro d Z
  let Q := d.input.proj finiteArities
  obtain ⟨_, _, surj, ⟨ff⟩⟩ := d.factors finiteArities
  obtain ⟨cc, hu, eq⟩ := d.actions finiteArities
  let fullQ : Q.Full := ff.full
  let faithfulQ : Q.Faithful := ff.faithful
  obtain ⟨T, ht, _, he⟩ := d.lift finiteArities _ cc d.input.B Q surj eq
    (d.leg finiteArities) Q hu eq (fun _ ↦ rfl)
  refine ⟨T, he, fun h ↦ ?_⟩
  have a := (congr_obj (ht false) (pair false)).symm.trans
    (h.trans (congr_obj (ht true) (pair false)))
  exact Bool.false_ne_true (congrArg _root_.Sigma.fst (Sum.inl.inj (congrArg original a)))

/-- Empty incoming fan at W with moving C₂ action (HTT Remark A.3.4.2). -/
def emptyMovingFan : Fan Empty where
  X i := i.elim
  Y := W
  catX i := i.elim
  thinX i := i.elim
  F i := i.elim
  A i := i.elim
  B := moving
  aa i := i.elim
  bb := moving_sq
  comm i := i.elim
  p := component
  surj b := ⟨rep b, component_rep b⟩
  hc := moving_homs
  unequal := UnequalComponents.unequal

def emptyMovingGap : Gap finiteArities (middle emptyMovingFan.input.data) false true := by
  refine finiteGap true
    [.inl (.inr (false, single)), .inl (.inr (false, pair false)), .inl (.inr (false, pair true)),
     .inl (.inr (true, single)), .inl (.inr (true, pair false)), .inl (.inr (true, pair true)),
     .inr single, .inr (pair false), .inr (pair true)] ?_ ?_
    [pair false, pair true] [single] ?_ ?_ ?_ (by decide)
  · simp [middle, input, SumX, emptyMovingFan, List.nodup_cons]
  · rintro ((⟨i, _⟩ | ⟨(_ | _), (_ | (_ | _))⟩) | (_ | (_ | _)))
    · exact i.elim
    all_goals simp
  · simp [middle, input, emptyMovingFan, List.nodup_cons]
  · intro x hx
    cases x with
    | single => cases hx with | tail _ h => cases h with | tail _ k => cases k
    | pair => rfl
  · rintro (_ | i) h
    · exact List.mem_cons_self
    · cases h

/-- Projective cofibrant replacement via the empty-fan case moves padded copies. -/
example :
    let d := emptyMovingFan
    let Z := d.input.Z finiteArities
    let z := (realize emptyMovingGap false (.inr (false, pair false)) rfl (blank _ _ _)).val
    Unequal (d.factored finiteArities (large := true) emptyMovingGap).p ∧
    ∃ T : Z ⥤ Z, rotate d.input.data ⋙ T = T ⋙ rotate d.input.data ∧
      T.obj ((rotate d.input.data).obj z) ≠ T.obj z := by
  intro d Z z
  let Q := d.input.proj finiteArities
  obtain ⟨_, _, surj, ⟨ff⟩⟩ := d.factors finiteArities
  obtain ⟨cc, _, eq⟩ := d.actions finiteArities
  let fullQ : Q.Full := ff.full
  let faithfulQ : Q.Faithful := ff.faithful
  obtain ⟨T, _, hq, he⟩ := d.lift finiteArities _ cc d.input.B Q surj eq
    (fun i ↦ i.elim) Q (fun i ↦ i.elim) eq (fun i ↦ i.elim)
  refine ⟨(d.factored finiteArities (large := true) emptyMovingGap).unequal, T, he, fun h ↦ ?_⟩
  have hq' (w) : Q.obj (T.obj w) = Q.obj w := congr_obj hq w
  have hz : Q.obj ((rotate d.input.data).obj z) = Q.obj z :=
    (hq' _).symm.trans ((congrArg Q.obj h).trans (hq' _))
  have hm := (congr_obj eq z).symm.trans hz
  exact (show pair true ≠ pair false by intro k; cases k) hm

end Moving

end Fan

end

end HigherToposTheory.Examples.UnequalComponents.Padding.Incoming
