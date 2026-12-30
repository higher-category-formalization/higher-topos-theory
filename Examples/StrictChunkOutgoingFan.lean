module

public import Examples.StrictChunkOutgoing
public import Mathlib.CategoryTheory.Pi.Basic

/-!
# Enriched assembly of outgoing product fans (Hub #3400)

For [HTT A.3.4.1(a)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=903) and
[Remark A.3.4.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=903), fix the index type
`I` of an outgoing fan `{F i : X ⥤ Y i}` (possibly empty) out of a two-component thin groupoid `X`
with unequal components. The product `∀ i, Y i` carries the factorwise action `Functor.pi B`.
Evaluation on each factor detects **equality** of functors and strict equivariance of 2-cells from
arbitrary (possibly nonthin) source categories, and `Functor.pi` preserves `IsIsofibration`.

Passing the assembled product functor `Functor.pi' F : X ⥤ ∀ i, Y i` to `Output` yields a padded
middle `Z` in the chunk (under the arity gap for that fan), an equivariant categorical equivalence
and projective trivial cofibration `incl : X ⥤ Z` lifting against arbitrary nonthin equivariant
isofibrations, an equivariant isofibration `proj : Z ⥤ ∀ i, Y i` whose components `leg i` factor
each `F i`, and mapping-groupoid / ordinary-nerve functoriality.

Simultaneous arity choice across an entire universe of fans, folk-model identification, and the
literal coherent-nerve comparison remain open.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor

namespace HigherToposTheory.Examples.UnequalComponents.Padding.Outgoing

noncomputable section

universe u u₁ u₂ v₁ v₂

/-- Products of folk fibrations (isofibrations) are isofibrations, without thinness assumptions. -/
theorem isofibration_pi {I : Type u} {K : I → Type u₁} {L : I → Type u₂}
    [∀ i, Category.{v₁} (K i)] [∀ i, Category.{v₂} (L i)]
    (Q : ∀ i, K i ⥤ L i) (hQ : ∀ i, IsIsofibration (Q i)) :
    IsIsofibration (CategoryTheory.Functor.pi Q) := by
  intro k l e
  have step (i : I) := hQ i (Pi.isoApp e i)
  let k' (i : I) : K i := (step i).choose
  have h (i : I) : (Q i).obj (k' i) = l i := (step i).choose_spec.choose
  let d (i : I) : k i ≅ k' i := (step i).choose_spec.choose_spec.choose
  have hd (i : I) : (Q i).mapIso (d i) ≪≫ eqToIso (h i) = Pi.isoApp e i :=
    (step i).choose_spec.choose_spec.choose_spec
  refine ⟨k', funext h, Pi.isoMk d, Iso.ext (funext fun i ↦ ?_)⟩
  have hdi := congrArg Iso.hom (hd i)
  change (Q i).map (d i).hom ≫ (eqToHom (funext h) : (CategoryTheory.Functor.pi Q).obj k' ⟶ l) i =
    e.hom i
  rw [CategoryTheory.Functor.eqToHom_proj]
  exact hdi

structure Fan (I : Type u) where
  X : Type u
  Y : I → Type u
  [catX : SmallCategory X]
  [catY : ∀ i, SmallCategory (Y i)]
  [thinX : Quiver.IsThin X]
  [thinY : ∀ i, Quiver.IsThin (Y i)]
  F : ∀ i, X ⥤ Y i
  A : X ⥤ X
  B : ∀ i, Y i ⥤ Y i
  aa : A ⋙ A = 𝟭 X
  bb : ∀ i, B i ⋙ B i = 𝟭 _
  comm : ∀ i, A ⋙ F i = F i ⋙ B i
  p : X → Bool
  surj : Function.Surjective p
  hc : ∀ i j : X, Nonempty (i ⟶ j) ↔ p i = p j
  unequal : Unequal p

attribute [instance] Fan.catX Fan.catY Fan.thinX Fan.thinY

namespace Fan

variable {I : Type u} (d e k : Fan I) (R : Arities.{u})

abbrev ProdY : Type u := ∀ i, d.Y i

instance prodThin : Quiver.IsThin d.ProdY := by
  intro x y
  constructor
  intro f g
  funext i
  exact Subsingleton.elim (f i) (g i)

def eval (i : I) : d.ProdY ⥤ d.Y i := Pi.eval d.Y i

theorem prod_ext {K : Type u₁} [Category.{v₁} K] {U V : K ⥤ d.ProdY}
    (h : ∀ i, U ⋙ d.eval i = V ⋙ d.eval i) : U = V :=
  CategoryTheory.Functor.pi_ext U V h

def output : Output where
  X := d.X
  Y := d.ProdY
  F := CategoryTheory.Functor.pi' d.F
  A := d.A
  B := CategoryTheory.Functor.pi d.B
  aa := d.aa
  bb := d.prod_ext fun i ↦ congrArg (d.eval i ⋙ ·) (d.bb i)
  comm := d.prod_ext d.comm
  p := d.p
  surj := d.surj
  hc := d.hc
  unequal := d.unequal

theorem eval_action (i : I) : d.output.B ⋙ d.eval i = d.eval i ⋙ d.B i := rfl

theorem eval_output (i : I) : d.output.F ⋙ d.eval i = d.F i := rfl

/-- Strict 1-cell universal property of the product in the presence of the C₂ action.
The source category `K` need not be thin. -/
theorem lift_unique {K : Type u₁} [Category.{v₁} K] (C : K ⥤ K) (U : ∀ i, K ⥤ d.Y i)
    (hu : ∀ i, C ⋙ U i = U i ⋙ d.B i) :
    ∃! T : K ⥤ d.ProdY, C ⋙ T = T ⋙ d.output.B ∧ ∀ i, T ⋙ d.eval i = U i := by
  refine ⟨CategoryTheory.Functor.pi' U, ⟨d.prod_ext hu, fun _ ↦ rfl⟩, ?_⟩
  exact fun _ h ↦ d.prod_ext h.2

/-- Enriched 2-cell universal property of the product: natural isomorphisms into `ProdY`
from an arbitrary (possibly nonthin) source category are uniquely assembled via `NatIso.pi'`. -/
theorem natIso_unique {K : Type u₁} [Category.{v₁} K] {S T : K ⥤ d.ProdY}
    (α : ∀ i, S ⋙ d.eval i ≅ T ⋙ d.eval i) :
    ∃! η : S ≅ T, ∀ i, isoWhiskerRight η (d.eval i) = α i := by
  refine ⟨NatIso.pi' α, fun _ ↦ ?_, fun η hη ↦ ?_⟩
  · apply Iso.ext; apply NatTrans.ext; funext _; rfl
  · apply Iso.ext; apply NatTrans.ext; funext x i
    exact congrArg (fun β : S ⋙ d.eval i ≅ T ⋙ d.eval i ↦ β.hom.app x) (hη i)

/-- Strict equivariance of a 2-cell into `ProdY` is detected factor by factor, without assuming
thinness of the source category `K`. -/
theorem natIso_equivariant {K : Type u₁} [Category.{v₁} K] (C : K ⥤ K) {S T : K ⥤ d.ProdY}
    (hs : C ⋙ S = S ⋙ d.output.B) (ht : C ⋙ T = T ⋙ d.output.B) (η : S ≅ T) :
    (∀ z, η.hom.app (C.obj z) ≫ eqToHom (congr_obj ht z) =
        eqToHom (congr_obj hs z) ≫ d.output.B.map (η.hom.app z)) ↔
      ∀ i z, (isoWhiskerRight η (d.eval i)).hom.app (C.obj z) ≫
          eqToHom (congr_obj (congrArg (· ⋙ d.eval i) ht) z) =
        eqToHom (congr_obj (congrArg (· ⋙ d.eval i) hs) z) ≫
          (d.B i).map ((isoWhiskerRight η (d.eval i)).hom.app z) := by
  constructor
  · intro h i z
    have hi := congrFun (h z) i
    dsimp only [Pi.comp_apply, isoWhiskerRight_hom, whiskerRight_app, eval, Pi.eval_map,
      output, CategoryTheory.Functor.pi_map] at hi ⊢
    erw [CategoryTheory.Functor.eqToHom_proj, CategoryTheory.Functor.eqToHom_proj] at hi
    exact hi
  · intro h z
    funext i
    have hi := h i z
    dsimp only [Pi.comp_apply, isoWhiskerRight_hom, whiskerRight_app, eval, Pi.eval_map,
      output, CategoryTheory.Functor.pi_map] at hi ⊢
    erw [CategoryTheory.Functor.eqToHom_proj, CategoryTheory.Functor.eqToHom_proj]
    exact hi

def leg (i : I) : d.output.Z R ⥤ d.Y i :=
  d.output.proj R ⋙ d.eval i

theorem factors :
    (∀ i, d.output.incl R ⋙ d.leg R i = d.F i) ∧
    Function.Injective (d.output.incl R).obj ∧
    Nonempty ((d.output.incl R).IsEquivalence) ∧
    IsIsofibration (d.output.proj R) := by
  obtain ⟨h, rest⟩ := d.output.factorization R
  exact ⟨fun i ↦ congrArg (· ⋙ d.eval i) h, rest⟩

theorem actions :
    d.output.rotate R ⋙ d.output.rotate R = 𝟭 _ ∧
    d.A ⋙ d.output.incl R = d.output.incl R ⋙ d.output.rotate R ∧
    (∀ i, d.output.rotate R ⋙ d.leg R i = d.leg R i ⋙ d.B i) ∧
    d.output.rotate R ⋙ d.output.proj R = d.output.proj R ⋙ d.output.B :=
  ⟨d.output.rotate_sq R,
    d.output.incl_equivariant R,
    fun i ↦ congrArg (· ⋙ d.eval i) (d.output.proj_equivariant R),
    d.output.proj_equivariant R⟩

/-- Projective trivial-cofibration lifting for the outgoing fan's left leg against any
equivariant isofibration `Q : K ⥤ L` between arbitrary (possibly nonthin) categories. -/
theorem lift {K : Type u₁} {L : Type u₂} [Category.{v₁} K] [Category.{v₂} L]
    (C : K ⥤ K) (cc : C ⋙ C = 𝟭 K) (M : L ⥤ L)
    (Q : K ⥤ L) (hQ : IsIsofibration Q) (eq : C ⋙ Q = Q ⋙ M)
    (U : d.X ⥤ K) (V : d.output.Z R ⥤ L)
    (hu : d.A ⋙ U = U ⋙ C) (hv : d.output.rotate R ⋙ V = V ⋙ M)
    (sq : U ⋙ Q = d.output.incl R ⋙ V) :
    ∃ T : d.output.Z R ⥤ K, d.output.incl R ⋙ T = U ∧ T ⋙ Q = V ∧
      d.output.rotate R ⋙ T = T ⋙ C :=
  d.output.projective_lift R C cc M Q hQ eq U V hu hv sq

/-- Factorwise projective lifting against an indexed family of equivariant isofibrations. -/
theorem lift_pi {J : Type u} {K : J → Type u₁} {L : J → Type u₂}
    [∀ j, Category.{v₁} (K j)] [∀ j, Category.{v₂} (L j)]
    (C : ∀ j, K j ⥤ K j) (cc : ∀ j, C j ⋙ C j = 𝟭 _) (M : ∀ j, L j ⥤ L j)
    (Q : ∀ j, K j ⥤ L j) (hQ : ∀ j, IsIsofibration (Q j)) (eq : ∀ j, C j ⋙ Q j = Q j ⋙ M j)
    (U : ∀ j, d.X ⥤ K j) (V : ∀ j, d.output.Z R ⥤ L j)
    (hu : ∀ j, d.A ⋙ U j = U j ⋙ C j) (hv : ∀ j, d.output.rotate R ⋙ V j = V j ⋙ M j)
    (sq : ∀ j, U j ⋙ Q j = d.output.incl R ⋙ V j) :
    ∃ T : d.output.Z R ⥤ ∀ j, K j,
      (∀ j, d.output.incl R ⋙ T ⋙ Pi.eval K j = U j) ∧
      (∀ j, (T ⋙ Pi.eval K j) ⋙ Q j = V j) ∧
      d.output.rotate R ⋙ T = T ⋙ CategoryTheory.Functor.pi C := by
  have cc' : CategoryTheory.Functor.pi C ⋙ CategoryTheory.Functor.pi C = 𝟭 _ :=
    CategoryTheory.Functor.pi_ext _ _ fun j ↦ congrArg (Pi.eval K j ⋙ ·) (cc j)
  have eq' :
      CategoryTheory.Functor.pi C ⋙ CategoryTheory.Functor.pi Q =
        CategoryTheory.Functor.pi Q ⋙ CategoryTheory.Functor.pi M :=
    CategoryTheory.Functor.pi_ext _ _ fun j ↦ congrArg (Pi.eval K j ⋙ ·) (eq j)
  have hu' : d.A ⋙ CategoryTheory.Functor.pi' U =
      CategoryTheory.Functor.pi' U ⋙ CategoryTheory.Functor.pi C :=
    CategoryTheory.Functor.pi_ext _ _ hu
  have hv' : d.output.rotate R ⋙ CategoryTheory.Functor.pi' V =
      CategoryTheory.Functor.pi' V ⋙ CategoryTheory.Functor.pi M :=
    CategoryTheory.Functor.pi_ext _ _ hv
  have sq' : CategoryTheory.Functor.pi' U ⋙ CategoryTheory.Functor.pi Q =
      d.output.incl R ⋙ CategoryTheory.Functor.pi' V :=
    CategoryTheory.Functor.pi_ext _ _ sq
  obtain ⟨T, ht, hq, he⟩ := d.lift R
    (CategoryTheory.Functor.pi C) cc' (CategoryTheory.Functor.pi M)
    (CategoryTheory.Functor.pi Q) (isofibration_pi Q hQ) eq'
    (CategoryTheory.Functor.pi' U) (CategoryTheory.Functor.pi' V) hu' hv' sq'
  exact ⟨T, fun j ↦ congrArg (· ⋙ Pi.eval K j) ht,
    fun j ↦ congrArg (· ⋙ Pi.eval L j) hq, he⟩

/-- Strict maps of outgoing fans; in particular there is one map at the shared source vertex. -/
structure Maps where
  S : d.X ⥤ e.X
  T : ∀ i, d.Y i ⥤ e.Y i
  square : ∀ i, d.F i ⋙ T i = S ⋙ e.F i
  source : d.A ⋙ S = S ⋙ e.A
  target : ∀ i, d.B i ⋙ T i = T i ⋙ e.B i

instance mapsGroupoid : Groupoid (Maps d e) where
  Hom s t := (s.S ≅ t.S) × (∀ i, s.T i ≅ t.T i)
  id _ := (Iso.refl _, fun _ ↦ Iso.refl _)
  comp a b := (a.1 ≪≫ b.1, fun i ↦ a.2 i ≪≫ b.2 i)
  inv a := (a.1.symm, fun i ↦ (a.2 i).symm)
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _
  inv_comp _ := Subsingleton.elim _ _
  comp_inv _ := Subsingleton.elim _ _

instance mapsThin : Quiver.IsThin (Maps d e) := fun s t ↦
  inferInstanceAs (Subsingleton ((s.S ≅ t.S) × (∀ i, s.T i ≅ t.T i)))

def sources : Maps d e ⥤ Core (d.X ⥤ e.X) where
  obj s := ⟨s.S⟩
  map a := ⟨a.1⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def targets (i : I) : Maps d e ⥤ Core (d.Y i ⥤ e.Y i) where
  obj s := ⟨s.T i⟩
  map a := ⟨a.2 i⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem constraints :
    (∀ i, targets d e i ⋙ ((whiskeringLeft _ _ _).obj (d.F i)).core =
      sources d e ⋙ ((whiskeringRight _ _ _).obj (e.F i)).core) ∧
    sources d e ⋙ ((whiskeringLeft _ _ _).obj d.A).core =
      sources d e ⋙ ((whiskeringRight _ _ _).obj e.A).core ∧
    ∀ i, targets d e i ⋙ ((whiskeringLeft _ _ _).obj (d.B i)).core =
      targets d e i ⋙ ((whiskeringRight _ _ _).obj (e.B i)).core :=
  ⟨fun i ↦ Incoming.Input.core_ext (fun s ↦ s.square i),
    Incoming.Input.core_ext (fun s ↦ s.source),
    fun i ↦ Incoming.Input.core_ext (fun s ↦ s.target i)⟩

variable {d e k}

def Maps.unit (d : Fan I) : Maps d d :=
  ⟨𝟭 _, fun _ ↦ 𝟭 _, fun _ ↦ rfl, rfl, fun _ ↦ rfl⟩

def Maps.paste (s : Maps d e) (t : Maps e k) : Maps d k where
  S := s.S ⋙ t.S
  T i := s.T i ⋙ t.T i
  square i := (congrArg (· ⋙ t.T i) (s.square i)).trans (congrArg (s.S ⋙ ·) (t.square i))
  source := (congrArg (· ⋙ t.S) (s.source)).trans (congrArg (s.S ⋙ ·) (t.source))
  target i := (congrArg (· ⋙ t.T i) (s.target i)).trans (congrArg (s.T i ⋙ ·) (t.target i))

def Maps.squareMap (s : Maps d e) : Output.Maps d.output e.output where
  S := s.S
  T := CategoryTheory.Functor.pi s.T
  square := e.prod_ext s.square
  source := s.source
  target := e.prod_ext fun i ↦ congrArg (d.eval i ⋙ ·) (s.target i)

variable (d e k)

def pasting : Maps d e × Maps e k ⥤ Maps d k where
  obj p := p.1.paste p.2
  map a := (NatIso.hcomp a.1.1 a.2.1, fun i ↦ NatIso.hcomp (a.1.2 i) (a.2.2 i))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

def assembly : Maps d e ⥤ Output.Maps d.output e.output where
  obj s := s.squareMap
  map a := (a.1, NatIso.pi a.2)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

theorem Maps.ext {s t : Maps d e} (h : s.S = t.S) (k : s.T = t.T) : s = t := by
  cases s; cases t; cases h; cases k; rfl

/-- When every target factor `d.Y i` is nonempty (automatic for fans in `U`, and vacuous when
`I` is empty), assembling target maps via `Functor.pi` is injective on fan maps. -/
theorem assembly_injective (hne : ∀ i, Nonempty (d.Y i)) :
    Function.Injective (assembly d e).obj := by
  open Classical in
  let y₀ : d.ProdY := fun j ↦ Classical.choice (hne j)
  let pt (i : I) (y : d.Y i) : d.ProdY := fun j ↦ if h : j = i then h ▸ y else y₀ j
  have hpt (i : I) (y : d.Y i) : pt i y i = y := dite_eq_left rfl
  intro s t h
  have hT : CategoryTheory.Functor.pi s.T = CategoryTheory.Functor.pi t.T :=
    congrArg Output.Maps.T h
  refine Maps.ext d e (congrArg Output.Maps.S h) (funext fun i ↦ ?_)
  refine CategoryTheory.Functor.ext (fun y ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  have hi := congrFun (congr_obj hT (pt i y)) i
  dsimp [CategoryTheory.Functor.pi] at hi
  rwa [hpt i y] at hi

/-- Under the same nonemptiness condition on leaf categories (satisfied by all objects of `U`
and vacuously for empty fans), `assembly` is fully faithful on mapping groupoids. -/
def assemblyFF (hne : ∀ i, Nonempty (d.Y i)) : (assembly d e).FullyFaithful where
  preimage {_ _} a :=
    open Classical in
    let y₀ : d.ProdY := fun j ↦ Classical.choice (hne j)
    let pt (i : I) (y : d.Y i) : d.ProdY := fun j ↦ if h : j = i then h ▸ y else y₀ j
    have hpt (i : I) (y : d.Y i) : pt i y i = y := dite_eq_left rfl
    (a.1, fun i ↦ NatIso.ofComponents
      (fun y ↦
        eqToIso (congrArg _ (hpt i y).symm) ≪≫
          Pi.isoApp (a.2.app (pt i y)) i ≪≫
          eqToIso (congrArg _ (hpt i y)))
      (fun _ ↦ Subsingleton.elim _ _))
  map_preimage _ := Subsingleton.elim _ _
  preimage_map _ := Subsingleton.elim _ _

theorem assembly_legs :
    assembly d e ⋙ Output.sources d.output e.output = sources d e ∧
    ∀ i, assembly d e ⋙ Output.targets d.output e.output ⋙
        ((whiskeringRight _ _ _).obj (e.eval i)).core =
      targets d e i ⋙ ((whiskeringLeft _ _ _).obj (d.eval i)).core :=
  ⟨rfl, fun _ ↦ Incoming.Input.core_ext (fun _ ↦ rfl)⟩

private theorem square_ext {s t : Output.Maps d.output e.output}
    (h : s.S = t.S) (k : s.T = t.T) : s = t := by
  cases s; cases t; cases h; cases k; rfl

theorem assembly_unit : (assembly d d).obj (Maps.unit d) = Output.Maps.unit d.output :=
  square_ext d d rfl (d.prod_ext fun _ ↦ rfl)

theorem assembly_comp :
    ((assembly d e).prod (assembly e k)) ⋙ Output.pasting d.output e.output k.output =
      pasting d e k ⋙ assembly d k := by
  refine CategoryTheory.Functor.ext ?_ (fun _ _ _ ↦ Subsingleton.elim _ _)
  rintro ⟨s, t⟩
  exact square_ext d k rfl (k.prod_ext fun _ ↦ rfl)

/-- Functor on mapping groupoids for the middle of the outgoing fan factorization. -/
def onCore : Maps d e ⥤ Core (d.output.Z R ⥤ e.output.Z R) :=
  assembly d e ⋙ Output.onCore d.output e.output R

theorem onCore_unit : (onCore d d R).obj (Maps.unit d) = ⟨𝟭 _⟩ :=
  (congrArg (Output.onCore d.output d.output R).obj (assembly_unit d)).trans
    (Output.onCore_unit d.output R)

theorem onCore_comp :
    ((onCore d e R).prod (onCore e k R)) ⋙ Output.horizontal d.output e.output k.output R =
      pasting d e k ⋙ onCore d k R :=
  (congrArg (((assembly d e).prod (assembly e k)) ⋙ ·)
    (Output.onCore_comp d.output e.output k.output R)).trans
    (congrArg (· ⋙ Output.onCore d.output k.output R) (assembly_comp d e k))

theorem onCore_equivariant :
    onCore d e R ⋙ ((whiskeringLeft _ _ _).obj (d.output.rotate R)).core =
      onCore d e R ⋙ ((whiskeringRight _ _ _).obj (e.output.rotate R)).core :=
  congrArg (assembly d e ⋙ ·) (Output.onCore_equivariant d.output e.output R)

theorem onCore_legs :
    onCore d e R ⋙ ((whiskeringLeft _ _ _).obj (d.output.incl R)).core =
      sources d e ⋙ ((whiskeringRight _ _ _).obj (e.output.incl R)).core ∧
    ∀ i, targets d e i ⋙ ((whiskeringLeft _ _ _).obj (d.leg R i)).core =
      onCore d e R ⋙ ((whiskeringRight _ _ _).obj (e.leg R i)).core := by
  obtain ⟨h, q⟩ := Output.onCore_legs d.output e.output R
  refine ⟨congrArg (assembly d e ⋙ ·) h, fun i ↦ Incoming.Input.core_ext (fun s ↦ ?_)⟩
  exact congrArg (fun f ↦ f.of ⋙ e.eval i) (congr_obj q s.squareMap)

def onNerve : nerve (Maps d e) ⟶ nerve (Core (d.output.Z R ⥤ e.output.Z R)) :=
  nerveMap (onCore d e R)

theorem onNerve_unit (n : SimplexCategoryᵒᵖ) :
    (onNerve d d R).app n ((CategoryTheory.Functor.const _).obj (Maps.unit d)) =
      (CategoryTheory.Functor.const _).obj ⟨𝟭 _⟩ := by
  rw [← onCore_unit d R]
  exact CategoryTheory.Functor.ext (fun _ ↦ rfl)
    (fun _ _ _ ↦ Core.hom_ext (Subsingleton.elim _ _))

theorem onNerve_comp (n : SimplexCategoryᵒᵖ) (x : (nerve (Maps d e)).obj n)
    (y : (nerve (Maps e k)).obj n) :
    (nerveMap (Output.horizontal d.output e.output k.output R)).app n
        (((onNerve d e R).app n x).prod' ((onNerve e k R).app n y)) =
      (onNerve d k R).app n ((nerveMap (pasting d e k)).app n (x.prod' y)) :=
  congrArg (fun F ↦ (nerveMap F).app n (x.prod' y)) (onCore_comp d e k R)

theorem onNerve_equivariant :
    onNerve d e R ≫ nerveMap ((whiskeringLeft _ _ _).obj (d.output.rotate R)).core =
      onNerve d e R ≫ nerveMap ((whiskeringRight _ _ _).obj (e.output.rotate R)).core :=
  congrArg nerveMap (onCore_equivariant d e R)

theorem onNerve_legs :
    onNerve d e R ≫ nerveMap ((whiskeringLeft _ _ _).obj (d.output.incl R)).core =
      nerveMap (sources d e) ≫ nerveMap ((whiskeringRight _ _ _).obj (e.output.incl R)).core ∧
    ∀ i, nerveMap (targets d e i) ≫ nerveMap ((whiskeringLeft _ _ _).obj (d.leg R i)).core =
      onNerve d e R ≫ nerveMap ((whiskeringRight _ _ _).obj (e.leg R i)).core :=
  ⟨congrArg nerveMap (onCore_legs d e R).1,
    fun i ↦ congrArg nerveMap ((onCore_legs d e R).2 i)⟩

/-- With the arity gap, the right legs out of the padded middle again form an outgoing fan whose
center lies in the unequal-component chunk. -/
def factored {large : Bool} (gap : Gap R d.output.middle (!large) large) : Fan I where
  X := d.output.Z R
  Y := d.Y
  F := d.leg R
  A := d.output.rotate R
  B := d.B
  aa := (d.actions R).1
  bb := d.bb
  comm := (d.actions R).2.2.1
  p := color
  surj := (d.output.in_chunk R (large := large) gap).1
  hc _ _ := ⟨fun ⟨a⟩ ↦ a.down.down, fun h ↦ ⟨⟨⟨h⟩⟩⟩⟩
  unequal := (d.output.in_chunk R (large := large) gap).2

def inclusionMap {large : Bool} (gap : Gap R d.output.middle (!large) large) :
    Maps d (d.factored R gap) where
  S := d.output.incl R
  T _ := 𝟭 _
  square i := ((d.factors R).1 i).symm
  source := (d.actions R).2.1
  target _ := rfl

section Factored

variable {a b c : Bool} (gd : Gap R d.output.middle (!a) a)
  (ge : Gap R e.output.middle (!b) b) (gk : Gap R k.output.middle (!c) c)

/-- The action on the padded middle induces a functor between mapping groupoids of the factored
outgoing fans, even when the two ends use different witness colors. -/
def factoredMaps : Maps d e ⥤ Maps (d.factored R gd) (e.factored R ge) where
  obj s :=
    { S := ((onCore d e R).obj s).of
      T := s.T
      square i := congrArg Core.of (congr_obj ((onCore_legs d e R).2 i) s)
      source := congrArg Core.of (congr_obj (onCore_equivariant d e R) s)
      target := s.target }
  map f := (((onCore d e R).map f).iso, f.2)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

theorem factoredMaps_unit :
    (factoredMaps d d R gd gd).obj (Maps.unit d) = Maps.unit (d.factored R gd) :=
  Maps.ext _ _ (congrArg Core.of (onCore_unit d R)) rfl

theorem factoredMaps_comp :
    ((factoredMaps d e R gd ge).prod (factoredMaps e k R ge gk)) ⋙ pasting _ _ _ =
      pasting d e k ⋙ factoredMaps d k R gd gk := by
  refine CategoryTheory.Functor.ext ?_ (fun _ _ _ ↦ Subsingleton.elim _ _)
  exact fun p ↦ Maps.ext _ _ (congrArg Core.of (congr_obj (onCore_comp d e k R) p)) rfl

/-- Pasting the left-leg inclusion before or after changing the outgoing fan gives strictly
the same functor on mapping groupoids, hence the same simplicial map on their nerves. -/
theorem inclusion_natural :
    (((CategoryTheory.Functor.const _).obj (d.inclusionMap R gd)).prod'
        (factoredMaps d e R gd ge)) ⋙ pasting _ _ _ =
      ((𝟭 (Maps d e)).prod'
        ((CategoryTheory.Functor.const _).obj (e.inclusionMap R ge))) ⋙ pasting _ _ _ := by
  refine CategoryTheory.Functor.ext ?_ (fun _ _ _ ↦ Subsingleton.elim _ _)
  exact fun s ↦ Maps.ext _ _ (congrArg Core.of (congr_obj (onCore_legs d e R).1 s)) rfl

end Factored

section Moving

open W Opposite
open scoped Simplicial

/-- Nonempty two-leg outgoing fan `{moving, 𝟭 W} : W → W × W` with moving C₂ actions on all
three copies of `W` (compare the diagonal factorization of HTT Notation A.3.4.7). -/
def movingFan : Fan Bool where
  X := W
  Y _ := W
  F b := if b then moving else 𝟭 W
  A := moving
  B _ := moving
  aa := moving_sq
  bb _ := moving_sq
  comm b := by cases b <;> rfl
  p := component
  surj b := ⟨rep b, component_rep b⟩
  hc := Incoming.moving_homs
  unequal := UnequalComponents.unequal

def movingMap : Maps movingFan movingFan where
  S := moving
  T _ := moving
  square i := (movingFan.comm i).symm
  source := rfl
  target _ := rfl

def movingEdge : movingMap ⟶ Maps.unit movingFan :=
  let i : moving ≅ 𝟭 W := comparison (fun x ↦ ⟨component_move x⟩)
  (i, fun _ ↦ i)

def movingFanGap : Gap finiteArities movingFan.output.middle false true := by
  let ws : List W := [single, pair false, pair true]
  have hws : ws.Nodup := by simp [ws, List.nodup_cons]
  have hcws : ∀ x : W, x ∈ ws := by rintro (_ | (_ | _)) <;> simp [ws]
  let mkFn (a b : W) : movingFan.ProdY := fun i ↦ if i then a else b
  have hmk : ∀ a₁ b₁ a₂ b₂, mkFn a₁ b₁ = mkFn a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂ := fun _ _ _ _ h ↦
    ⟨congrFun h true, congrFun h false⟩
  let pairs : List (Σ _ : W, W) := ws.flatMap fun a ↦ ws.map (Sigma.mk a)
  have hpairs : pairs.Nodup := Output.nodup_sigma hws _ (fun _ ↦ hws)
  let ys : List movingFan.ProdY := pairs.map fun p ↦ mkFn p.1 p.2
  have hy : ys.Nodup := by
    refine hpairs.map (fun p₁ p₂ h ↦ ?_)
    obtain ⟨h1, h2⟩ := hmk p₁.1 p₁.2 p₂.1 p₂.2 h
    rcases p₁ with ⟨a₁, b₁⟩
    rcases p₂ with ⟨a₂, b₂⟩
    dsimp at h1 h2
    subst h1 h2
    rfl
  have hcy : ∀ y : movingFan.ProdY, y ∈ ys := by
    intro y
    refine List.mem_map.mpr ⟨⟨y true, y false⟩,
      List.mem_flatMap.mpr ⟨y true, hcws _, List.mem_map.mpr ⟨y false, hcws _, rfl⟩⟩, ?_⟩
    funext b
    cases b <;> rfl
  exact Output.wOutputGap movingFan.output.F movingFan.output.A movingFan.output.B
    movingFan.output.aa movingFan.output.bb movingFan.output.comm ys hy hcy

/-- Evaluate the image nerve edge on a new padded copy over `pair false`. Projecting along the
two outgoing legs distinguishes both the two endpoints of the edge and the two fan factors. -/
example :
    let z := (realize movingFanGap false (.inl (pair false)) rfl (blank _ _ _)).val
    let edge := (onNerve movingFan movingFan finiteArities).app (op ⦋1⦌)
      (ComposableArrows.mk₁ movingEdge)
    let eval (b : Bool)
      (f : Core (movingFan.output.Z finiteArities ⥤ movingFan.output.Z finiteArities)) :=
      (movingFan.leg finiteArities b).obj (f.of.obj z)
    eval false edge.left = pair true ∧ eval false edge.right = pair false ∧
      eval true edge.right = pair true := by
  intro z edge eval
  have hl := congrFun (congr_obj (Output.change_legs finiteArities movingMap.squareMap).2 z) false
  have hr₀ := congrFun
    (congr_obj (Output.change_legs finiteArities (Maps.unit movingFan).squareMap).2 z) false
  have hr₁ := congrFun
    (congr_obj (Output.change_legs finiteArities (Maps.unit movingFan).squareMap).2 z) true
  exact ⟨hl.symm, hr₀.symm, hr₁.symm⟩

/-- Both outgoing model-class properties move objects nontrivially on `movingFan`:
(1) `IsIsofibration` of `proj` lifts a non-identity isomorphism in `W × W` to a padded object
outside the image of `incl`; and
(2) `lift` against `proj` produces an equivariant endofunctor of `Z` separating the free C₂ orbit
of a padded copy. -/
example :
    let d := movingFan
    let Z := d.output.Z finiteArities
    let z := (realize movingFanGap false (.inl (pair false)) rfl (blank _ _ _)).val
    (∃ w : Z, (∀ x : W, (d.output.incl finiteArities).obj x ≠ w) ∧
      (d.leg finiteArities false).obj w = pair false ∧
      (d.leg finiteArities true).obj w = pair false) ∧
    ∃ T : Z ⥤ Z, d.output.rotate finiteArities ⋙ T = T ⋙ d.output.rotate finiteArities ∧
      T.obj ((d.output.rotate finiteArities).obj z) ≠ T.obj z := by
  intro d Z z
  obtain ⟨_, _, _, hIso⟩ := d.factors finiteArities
  obtain ⟨cc, hu, _, eq⟩ := d.actions finiteArities
  let x₀ := (d.output.incl finiteArities).obj (pair false)
  let targetObj : d.ProdY := fun _ ↦ pair false
  let ψ : (d.output.proj finiteArities).obj x₀ ≅ targetObj :=
    Pi.isoMk fun b ↦ by
      cases b
      · exact Iso.refl (pair false)
      · exact arrowIso ⟨rfl⟩
  obtain ⟨w, hw, _, _⟩ := hIso ψ
  have hnot : ∀ x : W, (d.output.incl finiteArities).obj x ≠ w := by
    intro x hx
    have h0 : (d.leg finiteArities false).obj ((d.output.incl finiteArities).obj x) = pair false :=
      congrFun ((congrArg (d.output.proj finiteArities).obj hx).trans hw) false
    have h1 : (d.leg finiteArities true).obj ((d.output.incl finiteArities).obj x) = pair false :=
      congrFun ((congrArg (d.output.proj finiteArities).obj hx).trans hw) true
    change x = pair false at h0
    change move x = pair false at h1
    rw [h0] at h1
    cases h1
  obtain ⟨T, _, hq, he⟩ := d.lift finiteArities
    (d.output.rotate finiteArities) cc d.output.B (d.output.proj finiteArities) hIso eq
    (d.output.incl finiteArities) (d.output.proj finiteArities) hu eq rfl
  refine ⟨⟨w, hnot, congrFun hw false, congrFun hw true⟩, T, he, fun h ↦ ?_⟩
  have hq' (u) : (d.output.proj finiteArities).obj (T.obj u) =
      (d.output.proj finiteArities).obj u := congr_obj hq u
  have hz : (d.output.proj finiteArities).obj ((d.output.rotate finiteArities).obj z) =
      (d.output.proj finiteArities).obj z :=
    (hq' _).symm.trans ((congrArg (d.output.proj finiteArities).obj h).trans (hq' _))
  have hm := congrFun ((congr_obj eq z).symm.trans hz) false
  exact (show pair true ≠ pair false by intro k; cases k) hm

/-- Empty outgoing fan at `W` with moving C₂ action (HTT Remark A.3.4.2: functorial projective
fibrant replacement inside the unequal-component chunk). -/
def emptyMovingFan : Fan Empty where
  X := W
  Y i := i.elim
  catY i := i.elim
  thinY i := i.elim
  F i := i.elim
  A := moving
  B i := i.elim
  aa := moving_sq
  bb i := i.elim
  comm i := i.elim
  p := component
  surj b := ⟨rep b, component_rep b⟩
  hc := Incoming.moving_homs
  unequal := UnequalComponents.unequal

def emptyMovingGap : Gap finiteArities emptyMovingFan.output.middle false true :=
  Output.wOutputGap emptyMovingFan.output.F emptyMovingFan.output.A emptyMovingFan.output.B
    emptyMovingFan.output.aa emptyMovingFan.output.bb emptyMovingFan.output.comm
    [(fun i : Empty ↦ i.elim : emptyMovingFan.output.Y)] (List.nodup_singleton _)
    (fun _ ↦ List.mem_singleton.mpr (funext fun i ↦ i.elim))

def emptyMovingMap : Maps emptyMovingFan emptyMovingFan where
  S := moving
  T i := i.elim
  square i := i.elim
  source := rfl
  target i := i.elim

def emptyMovingEdge : emptyMovingMap ⟶ Maps.unit emptyMovingFan :=
  (comparison (fun x ↦ ⟨component_move x⟩), fun i ↦ i.elim)

/-- The empty-fan fibrant replacement lies in the chunk, `assembly` is fully faithful on its
mapping groupoid, the image nerve edge separates `pair true` and `pair false` under `retract`,
and projective lifting against the equivariant isofibration `retract : Z ⥤ W` moves padded copies. -/
example :
    let d := emptyMovingFan
    let Z := d.output.Z finiteArities
    let z := (realize emptyMovingGap false (.inl (pair false)) rfl (blank _ _ _)).val
    let edge := (onNerve d d finiteArities).app (op ⦋1⦌) (ComposableArrows.mk₁ emptyMovingEdge)
    let eval (f : Core (Z ⥤ Z)) := (d.output.retract finiteArities).obj (f.of.obj z)
    Unequal (d.factored finiteArities (large := true) emptyMovingGap).p ∧
    Nonempty (assembly d d).FullyFaithful ∧
    eval edge.left = pair true ∧ eval edge.right = pair false ∧
    ∃ T : Z ⥤ Z, d.output.rotate finiteArities ⋙ T = T ⋙ d.output.rotate finiteArities ∧
      T.obj ((d.output.rotate finiteArities).obj z) ≠ T.obj z := by
  intro d Z z edge eval
  let Q : Z ⥤ W := d.output.retract finiteArities
  let ffQ : Q.FullyFaithful := (d.output.equivalence finiteArities).fullyFaithfulInverse
  let fullQ : Q.Full := ffQ.full
  let faithfulQ : Q.Faithful := ffQ.faithful
  have hQ : IsIsofibration Q :=
    isofibration_of_surjective_ff Q (fun x ↦ ⟨(d.output.incl finiteArities).obj x, rfl⟩)
  have eqQ : d.output.rotate finiteArities ⋙ Q = Q ⋙ moving :=
    d.output.retract_equivariant finiteArities
  obtain ⟨cc, hincl, _, _⟩ := d.actions finiteArities
  obtain ⟨T, _, hq, he⟩ := d.lift finiteArities
    (d.output.rotate finiteArities) cc moving Q hQ eqQ
    (d.output.incl finiteArities) Q hincl eqQ rfl
  have hleft : eval edge.left = pair true := by
    change d.output.baseX (original (map emptyMovingMap.squareMap.induced id z)) = pair true
    rw [original_map]
    rfl
  have hright : eval edge.right = pair false := by
    change Q.obj ((Output.changeFunctor finiteArities (Maps.unit d).squareMap).obj z) = pair false
    have hu : (Maps.unit d).squareMap = Output.Maps.unit d.output := assembly_unit d
    rw [hu, Output.change_unit]
    rfl
  refine ⟨(d.factored finiteArities (large := true) emptyMovingGap).unequal,
    ⟨assemblyFF d d (fun i ↦ i.elim)⟩, hleft, hright, T, he, fun h ↦ ?_⟩
  have hq' (u) : Q.obj (T.obj u) = Q.obj u := congr_obj hq u
  have hz : Q.obj ((d.output.rotate finiteArities).obj z) = Q.obj z :=
    (hq' _).symm.trans ((congrArg Q.obj h).trans (hq' _))
  have hm := (congr_obj eqQ z).symm.trans hz
  exact (show pair true ≠ pair false by intro k; cases k) hm

end Moving

end Fan

end

end HigherToposTheory.Examples.UnequalComponents.Padding.Outgoing
