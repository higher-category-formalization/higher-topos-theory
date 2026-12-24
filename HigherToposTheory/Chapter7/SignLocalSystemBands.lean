module

public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Mathlib.CategoryTheory.Groupoid

/-!
# Homotopy-class change of base for discrete bands via the sign local system

This module tests homotopy-class change of base for discrete bands at
[HTT Notation 7.2.2.22 and Remark 7.2.2.23](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=749)
(April 9, 2017, printed pp. 731–732) using the sign local system of discrete abelian groups `ℤ` on
`B(C₂)` in the `∞`-topos of spaces (Hub #3855).

Let `η : * → B(C₂)` be the basepoint map and let `L` be the local system on `B(C₂)` with fiber `ℤ`
whose nonidentity loop acts by negation. For an abelian group `A`, a coherent fiberwise band
equivalence over `η` is an additive isomorphism `e : A ≃+ ℤ`, and a morphism between lifts records a
base loop `g ∈ C₂` transporting `e` to `sign g ∘ e`.

## Main results

* `Base`, `Integers`, `sign`, `localSystem`: the one-object groupoid `B(C₂)` and the sign local
  system `B(C₂) ⥤ Integers`.
* `all_automorphisms`: every additive automorphism of `ℤ` is `sign b` for some `b : Bool`.
* `Lift`, `LiftHom`, `projection`: the groupoid of coherent band lifts over `η` and its projection
  to `B(C₂)`.
* `prior_to_pi_zero`, `fixed_loop_iff`, `strict_fiber_has_two_points`: before passing to `π₀`, an
  arrow over `𝟙 Base.pt` exists precisely when the two lifts are equal; over `ℤ` there are two
  distinct lifts that lie in the same connected component of `nerve (Lift ℤ)`.
* `projection_isStronglyCartesian`, `projection_isFibered`: as a separate fact about the mapping
  groupoid `Lift A` over `Map(*, B(C₂)) = B(C₂)`, the projection `Lift A ⥤ Base` lifts each
  specified loop and is an ordinary Grothendieck fibration.
* `pre_bijective`: the direct positive contrast before passing to `SSet.π₀` — precomposition
  `pre u : (A ≃+ A) → Lift A` is bijective, so vertical factorization in `Lift A` is unique.
* `components_eq`, `components_subsingleton`, `unique_lift_arrow`: every pair of coherent lifts is
  connected by a unique arrow in `Lift A`, so `SSet.π₀ (nerve (Lift A))` is a subsingleton.
* `flip_not_id`, `vertical_cancellation_fails`, `not_unique_vertical_factorization`,
  `not_unique_any_class`: after passing to `SSet.π₀ (nerve (Lift A))`, precomposing any lift `u`
  by the two distinct vertical automorphisms `AddEquiv.refl A` and `flip u` yields the same
  connected component, so uniqueness of vertical factorization fails.
* `ArrowBase`, `HomotopyTotal`, `homotopyProjection`, `not_isCartesian_homotopyProjection`,
  `not_isPreFibered_homotopyProjection`, `not_isFibered_homotopyProjection`: in the hand-built
  two-object 1-category `HomotopyTotal A` over the walking arrow `ArrowBase` whose hom-set over
  `baseArrow` is `SSet.π₀ (nerve (Lift A))` and whose vertical automorphisms over `pt` are
  `A ≃+ A`, no morphism over `baseArrow` satisfies Mathlib's `Functor.IsCartesian`, so
  `homotopyProjection A` fails to be prefibered or fibered (with the non-vacuous content being
  the case where `Lift A` is nonempty, such as `A = ℤ` or `A = Fin 1 → ℤ`).

## Scope

The Lean declarations in this module formalize the mapping groupoid `Lift A ⥤ Base` and the
hand-built two-object category `HomotopyTotal A` over the walking arrow `ArrowBase`. Identifying
`HomotopyTotal A` with a two-object piece of the homotopy category of the coherent total band
construction over spaces (with abelian group objects of `Disc(X/U)` and projection to `h(Spaces)`)
is a mathematical interpretation outside this module; no declaration here relates `HomotopyTotal`
to `Spaces`, abelian group objects of `Disc(X/U)`, or a homotopy category.

Under that external interpretation, this serves as a concrete counterexample to asserting that
taking `π₀` on mapping spaces of coherent band lifts automatically yields an ordinary Grothendieck
fibration over `h(Spaces)`. The like-for-like positive contrast before `π₀` is `pre_bijective`
(unique vertical factorization in `Lift A`), whereas `projection_isFibered` is a separate fact
about the mapping groupoid `Lift A ⥤ Base` (taking `π₀` of `projection` gives a map of one-point
sets, not `homotopyProjection`). This module does not assert a blanket refutation of alternative
1-categorical definitions of `Band(𝒳)` or of the marked-gerbe statements HTT 7.2.2.24–25.
-/

@[expose] public section

open CategoryTheory

namespace HigherToposTheory.SignLocalSystemBands

/-- One-object groupoid presentation of the base space `B(C₂)`. -/
inductive Base where
  | pt

instance : Groupoid Base where
  Hom _ _ := Bool
  id _ := false
  comp f g := f ^^ g
  inv f := f
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by cases f <;> cases g <;> cases h <;> rfl
  inv_comp f := by cases f <;> rfl
  comp_inv f := by cases f <;> rfl

/-- One-object subgroupoid of abelian groups on the object `ℤ`. -/
inductive Integers where
  | obj

instance : Groupoid Integers where
  Hom _ _ := ℤ ≃+ ℤ
  id _ := AddEquiv.refl _
  comp f g := f.trans g
  inv f := f.symm
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl
  inv_comp f := AddEquiv.ext f.apply_symm_apply
  comp_inv f := AddEquiv.ext f.symm_apply_apply

/-- The sign action of `C₂` on `ℤ`: `false` acts by the identity and `true` acts by negation. -/
def sign : Bool → (ℤ ≃+ ℤ)
  | false => AddEquiv.refl _
  | true => AddEquiv.neg _

/-- The sign action is a group homomorphism from `(Bool, xor)` to `Aut(ℤ)`. -/
theorem sign_xor (i j : Bool) : sign (i ^^ j) = (sign i).trans (sign j) := by
  cases i <;> cases j <;> apply AddEquiv.ext <;> intro n <;> simp [sign]

/-- The sign action is faithful, witnessed by evaluating at `1 : ℤ`. -/
theorem sign_faithful {i j : Bool} (h : sign i (1 : ℤ) = sign j 1) : i = j := by
  cases i <;> cases j <;> simp_all [sign]

/-- The sign local system of abelian groups on `B(C₂)`. -/
def localSystem : Base ⥤ Integers where
  obj _ := .obj
  map f := sign f
  map_id _ := rfl
  map_comp f g := sign_xor f g

/-- Every additive automorphism of `ℤ` is one of the two signs. -/
theorem all_automorphisms (e : ℤ ≃+ ℤ) : ∃ b, e = sign b := by
  have lin (g : ℤ ≃+ ℤ) (n : ℤ) : g n = n * g 1 := by
    simpa [zsmul_eq_mul] using map_zsmul g n (1 : ℤ)
  have hp : e 1 * e.symm 1 = 1 := by
    rw [mul_comm, ← lin, e.apply_symm_apply]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hp with h | h
  · exact ⟨false, AddEquiv.ext fun n ↦ by rw [lin e, h]; simp [sign]⟩
  · exact ⟨true, AddEquiv.ext fun n ↦ by rw [lin e, h]; simp [sign]⟩

section CoherentLifts

variable (A : Type) [AddCommGroup A]

/-- A coherent fiberwise band lift at the chosen basepoint of `B(C₂)`. -/
@[ext]
structure Lift where
  /-- The underlying additive equivalence with the fiber `ℤ`. -/
  e : A ≃+ ℤ

variable {A}

/-- A morphism between coherent band lifts records a base loop in `B(C₂)` and its transport
coherence. -/
@[ext]
structure LiftHom (u v : Lift A) where
  /-- The base loop in `B(C₂)`. -/
  loop : Bool
  /-- Transport coherence along the sign local system. -/
  transport : ∀ a, v.e a = sign loop (u.e a)

instance : Groupoid (Lift A) where
  Hom := LiftHom
  id u := ⟨false, fun _ ↦ rfl⟩
  comp f g := ⟨f.loop ^^ g.loop, fun a ↦ by rw [sign_xor, g.transport, f.transport]; rfl⟩
  inv {u v} f := ⟨f.loop, fun a ↦ by
    rw [f.transport]
    cases f.loop <;> simp [sign]⟩
  id_comp f := LiftHom.ext (Bool.false_xor f.loop)
  comp_id f := LiftHom.ext (Bool.xor_false f.loop)
  assoc f g h := LiftHom.ext (Bool.xor_assoc ..)
  inv_comp f := LiftHom.ext (Bool.xor_self f.loop)
  comp_inv f := LiftHom.ext (Bool.xor_self f.loop)

/-- Projection from the groupoid of coherent band lifts to the base space `B(C₂)`. -/
def projection : Lift A ⥤ Base where
  obj _ := .pt
  map f := f.loop

/-- Transport of a coherent lift along a base loop `g : Bool`. -/
def transport (g : Bool) (u : Lift A) : Lift A :=
  ⟨u.e.trans (sign g)⟩

/-- The canonical lift morphism covering a base loop `g : Bool`. -/
def covered (g : Bool) (u : Lift A) : u ⟶ transport g u :=
  ⟨g, fun _ ↦ rfl⟩

/-- Before taking `π₀`, an arrow over the identity loop exists only between equal lifts. -/
theorem prior_to_pi_zero (u v : Lift A) (f : u ⟶ v)
    (h : projection.map f = (𝟙 Base.pt)) : u = v := by
  have h' : f.loop = false := h
  apply Lift.ext
  apply AddEquiv.ext
  intro a
  simpa [h', sign] using (f.transport a).symm

/-- Two lifts admit a morphism over the identity loop `false` iff they are equal. -/
theorem fixed_loop_iff (u v : Lift A) : (∃ f : u ⟶ v, f.loop = false) ↔ u = v := by
  constructor
  · rintro ⟨f, h⟩
    exact prior_to_pi_zero u v f h
  · rintro rfl
    exact ⟨𝟙 u, rfl⟩

instance (u v : Lift A) : Subsingleton (u ⟶ v) where
  allEq f g := LiftHom.ext (sign_faithful (by
    have h := (f.transport (u.e.symm 1)).symm.trans (g.transport (u.e.symm 1))
    simpa using h))

/-- Every pair of coherent band lifts is connected by a unique morphism in `Lift A`. -/
theorem unique_lift_arrow (u v : Lift A) : ∃! _f : u ⟶ v, True := by
  obtain ⟨g, hg⟩ := all_automorphisms (u.e.symm.trans v.e)
  let f : u ⟶ v := ⟨g, fun a ↦ by rw [← hg]; simp⟩
  exact ⟨f, trivial, fun _ _ ↦ Subsingleton.elim ..⟩

/-- Every morphism in `Lift A` is strongly Cartesian for the coherent groupoid projection to
`B(C₂)`. -/
theorem projection_isStronglyCartesian {u v : Lift A} (f : u ⟶ v) :
    (projection (A := A)).IsStronglyCartesian ((projection (A := A)).map f) f where
  universal_property' {a'} g φ' hφ' := by
    obtain ⟨χ, -, -⟩ := unique_lift_arrow a' u
    have hcomp : χ ≫ f = φ' := Subsingleton.elim _ _
    have hloop_eq : (projection (A := A)).map φ' = g ≫ (projection (A := A)).map f :=
      (IsHomLift.eq_of_isHomLift (projection (A := A)) _ φ').symm
    have hχ : (projection (A := A)).map χ = g := by
      have hmap : (projection (A := A)).map (χ ≫ f) = (projection (A := A)).map φ' :=
        congrArg (projection (A := A)).map hcomp
      have h1 : ((projection (A := A)).map χ ^^ (projection (A := A)).map f) =
          (g ^^ (projection (A := A)).map f) := hmap.trans hloop_eq
      cases h2 : (projection (A := A)).map χ <;> cases h3 : g <;>
        cases h4 : (projection (A := A)).map f <;> simp_all
    have hlift : (projection (A := A)).IsHomLift g χ := by
      rw [← hχ]
      exact IsHomLift.map (projection (A := A)) χ
    exact ⟨χ, ⟨hlift, hcomp⟩, fun ψ _ ↦ Subsingleton.elim ψ χ⟩

/-- As a separate fact about the mapping groupoid `Lift A` over `Map(*, B(C₂)) = B(C₂)`, the
projection `Lift A ⥤ Base` is an ordinary Grothendieck fibration (distinct from the walking-arrow
total-category projection `homotopyProjection`). -/
theorem projection_isFibered : (projection (A := A)).IsFibered := by
  refine Functor.IsFibered.of_exists_isStronglyCartesian fun v R g ↦ ?_
  cases R
  let u : Lift A := transport g v
  let φ : u ⟶ v := ⟨g, fun a ↦ by
    change v.e a = sign g (sign g (v.e a))
    cases g <;> simp [sign]⟩
  have hmap : (projection (A := A)).map φ = g := rfl
  exact ⟨u, φ, hmap ▸ projection_isStronglyCartesian φ⟩

/-- The nontrivial vertical automorphism of `A` induced by negation through a lift `u`. -/
def flip (u : Lift A) : A ≃+ A :=
  (u.e.trans (sign true)).trans u.e.symm

/-- The vertical automorphism `flip u` is not the identity. -/
theorem flip_not_id (u : Lift A) : flip u ≠ AddEquiv.refl A := by
  intro h
  have he := congrArg (fun e : A ≃+ A ↦ u.e (e (u.e.symm 1))) h
  simp [flip, sign] at he

/-- Precomposition of a coherent lift by a vertical automorphism of `A`. -/
def pre (u : Lift A) (f : A ≃+ A) : Lift A :=
  ⟨f.trans u.e⟩

/-- Precomposing `u` by `flip u` agrees with transporting `u` along the nonidentity loop. -/
theorem pre_flip (u : Lift A) : pre u (flip u) = transport true u := by
  apply Lift.ext
  apply AddEquiv.ext
  intro z
  simp [pre, flip, transport, sign]

/-- Precomposing `u` by the identity automorphism leaves `u` unchanged. -/
theorem pre_id (u : Lift A) : pre u (AddEquiv.refl A) = u := by
  apply Lift.ext
  apply AddEquiv.ext
  intro z
  rfl

/-- Before passing to `SSet.π₀`, precomposition by vertical automorphisms `A ≃+ A` is bijective
on coherent lifts: vertical factorization in `Lift A` is unique, in direct like-for-like contrast
to `vertical_cancellation_fails` and `not_unique_vertical_factorization` after passing to `π₀`. -/
theorem pre_bijective (u : Lift A) : Function.Bijective (pre u) := by
  refine ⟨fun f g h ↦ AddEquiv.ext fun a ↦ u.e.injective ?_,
    fun v ↦ ⟨v.e.trans u.e.symm, ?_⟩⟩
  · exact DFunLike.congr_fun (congrArg Lift.e h) a
  · exact Lift.ext (AddEquiv.ext fun a ↦ u.e.apply_symm_apply _)

/-- Precomposition by a vertical automorphism `f : A ≃+ A` acts functorially on `Lift A`. -/
def preFunctor (f : A ≃+ A) : Lift A ⥤ Lift A where
  obj u := pre u f
  map φ := ⟨φ.loop, fun a ↦ φ.transport (f a)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The connected component of a coherent lift in `SSet.π₀ (nerve (Lift A))`. -/
noncomputable def component (u : Lift A) : SSet.π₀ (nerve (Lift A)) :=
  SSet.π₀.mk (X := nerve (Lift A)) (nerveEquiv.symm u)

/-- The functorial action of `preFunctor f` on `SSet.π₀ (nerve (Lift A))` sends `component u` to
`component (pre u f)`. -/
theorem mapπ₀_preFunctor_component (f : A ≃+ A) (u : Lift A) :
    SSet.mapπ₀ (nerveMap (preFunctor f)) (component u) = component (pre u f) := by
  change SSet.π₀.mk (X := nerve (Lift A)) ((nerveMap (preFunctor f)).app _ (nerveEquiv.symm u)) =
    SSet.π₀.mk (X := nerve (Lift A)) (nerveEquiv.symm (pre u f))
  congr 1

/-- Any two coherent lifts lie in the same connected component of `nerve (Lift A)`. -/
theorem components_eq (u v : Lift A) : component u = component v := by
  obtain ⟨g, hg⟩ := all_automorphisms (u.e.symm.trans v.e)
  have hu : transport g u = v := by
    apply Lift.ext
    apply AddEquiv.ext
    intro a
    change sign g (u.e a) = v.e a
    rw [← hg]
    simp
  rw [← hu]
  exact SSet.π₀.sound (nerve.edgeMk (covered g u))

/-- The set of connected components `SSet.π₀ (nerve (Lift A))` has at most one element. -/
theorem components_subsingleton : Subsingleton (SSet.π₀ (nerve (Lift A))) := by
  constructor
  intro x y
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective x
  obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective y
  obtain ⟨u, rfl⟩ := nerveEquiv.symm.surjective v
  obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective w
  exact components_eq u z

/-- Precomposition by vertical automorphisms fails to be injective after taking `π₀`. -/
theorem vertical_cancellation_fails (u : Lift A) :
    ¬ Function.Injective (fun vertical : A ≃+ A ↦ component (pre u vertical)) := by
  intro hc
  exact flip_not_id u (hc (components_eq (pre u (flip u)) (pre u (AddEquiv.refl A))))

/-- Uniqueness of vertical factorization fails for every coherent lift after taking `π₀`. -/
theorem not_unique_vertical_factorization (u : Lift A) :
    ¬ ∃! vertical : A ≃+ A, component (pre u vertical) = component u := by
  rintro ⟨f, _, hu⟩
  have h₁ := hu (flip u) (components_eq _ _)
  have h₂ := hu (AddEquiv.refl A) (components_eq _ _)
  exact flip_not_id u (h₁.trans h₂.symm)

/-- For every homotopy class in `SSet.π₀ (nerve (Lift A))`, uniqueness of vertical factorization
fails at a representing lift. -/
theorem not_unique_any_class (u : SSet.π₀ (nerve (Lift A))) :
    ∃ v : Lift A, component v = u ∧
      ¬ ∃! vertical : A ≃+ A, component (pre v vertical) = u := by
  obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective u
  obtain ⟨v, rfl⟩ := nerveEquiv.symm.surjective w
  exact ⟨v, rfl, not_unique_vertical_factorization v⟩

/-- Over `ℤ`, the strict fiber over `𝟙 Base.pt` has two distinct lifts with the same `π₀`-class
and no arrow over `𝟙 Base.pt` between them. -/
theorem strict_fiber_has_two_points :
    ∃ u v : Lift ℤ, u ≠ v ∧ component u = component v ∧
      ¬ ∃ f : u ⟶ v, projection.map f = (𝟙 Base.pt) := by
  let u : Lift ℤ := ⟨AddEquiv.refl _⟩
  let v := transport true u
  have ne : u ≠ v := by
    intro eq
    have he := congrArg (fun z : Lift ℤ ↦ z.e 1) eq
    simp [u, v, transport, sign] at he
  exact ⟨u, v, ne, components_eq u v, fun ⟨f, h⟩ ↦ ne (prior_to_pi_zero u v f h)⟩

end CoherentLifts

section HomotopyTotalCategory

/-- The hand-built two-object walking-arrow base category, intended (under the external
interpretation) to model the morphism `[η] : * → B(C₂)` in `h(Spaces)`. -/
inductive ArrowBase where
  | pt
  | target

/-- Morphisms in `ArrowBase`: identities at `pt` and `target`, and the single arrow
`pt → target`. -/
def ArrowBaseHom : ArrowBase → ArrowBase → Type
  | .pt, .pt => PUnit
  | .pt, .target => PUnit
  | .target, .target => PUnit
  | .target, .pt => PEmpty

instance (X Y : ArrowBase) : Subsingleton (ArrowBaseHom X Y) := by
  cases X <;> cases Y <;> dsimp [ArrowBaseHom] <;> infer_instance

instance : SmallCategory ArrowBase where
  Hom := ArrowBaseHom
  id
    | .pt => PUnit.unit
    | .target => PUnit.unit
  comp {X Y Z} f g := by
    cases X <;> cases Y <;> cases Z
    · exact PUnit.unit
    · exact PUnit.unit
    · exact PEmpty.elim g
    · exact PUnit.unit
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · exact PEmpty.elim g
    · exact PUnit.unit
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

instance (X Y : ArrowBase) : Subsingleton (X ⟶ Y) :=
  inferInstanceAs (Subsingleton (ArrowBaseHom X Y))

/-- The unique nonidentity arrow `pt ⟶ target` in `ArrowBase`, representing `[η] : * → B(C₂)`. -/
def baseArrow : ArrowBase.pt ⟶ ArrowBase.target :=
  PUnit.unit

/-- Two-object homotopy-class total category over `ArrowBase`: `source` sits over `pt` with
vertical automorphisms `A ≃+ A`, `target` sits over `target`, and morphisms `source ⟶ target` are
the connected components `SSet.π₀ (nerve (Lift A))` of coherent band lifts. -/
inductive HomotopyTotal (A : Type) [AddCommGroup A] where
  | source
  | target

variable (A : Type) [AddCommGroup A]

/-- Morphisms in `HomotopyTotal A`. The endomorphism set `target ⟶ target` is `PUnit` because,
although negation is a nonidentity automorphism of `localSystem`, the self-homotopy of `id` on
`B(C₂)` given by the nontrivial loop identifies it with the identity after passing to `π₀`. -/
def HomotopyTotalHom : HomotopyTotal A → HomotopyTotal A → Type
  | .source, .source => A ≃+ A
  | .source, .target => SSet.π₀ (nerve (Lift A))
  | .target, .target => PUnit
  | .target, .source => PEmpty

noncomputable instance : SmallCategory (HomotopyTotal A) where
  Hom := HomotopyTotalHom A
  id
    | .source => AddEquiv.refl A
    | .target => PUnit.unit
  comp {X Y Z} f g := by
    cases X <;> cases Y <;> cases Z
    · exact f.trans g
    · exact SSet.mapπ₀ (nerveMap (preFunctor f)) g
    · exact PEmpty.elim g
    · exact f
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · exact PEmpty.elim g
    · exact PUnit.unit
  id_comp {X Y} f := by
    cases X <;> cases Y
    · exact AddEquiv.ext fun _ ↦ rfl
    · exact (components_subsingleton (A := A)).elim _ _
    · exact PEmpty.elim f
    · rfl
  comp_id {X Y} f := by
    cases X <;> cases Y
    · exact AddEquiv.ext fun _ ↦ rfl
    · rfl
    · exact PEmpty.elim f
    · rfl
  assoc {W X Y Z} f g h := by
    cases W <;> cases X <;> cases Y <;> cases Z
    · exact AddEquiv.ext fun _ ↦ rfl
    · exact (components_subsingleton (A := A)).elim _ _
    · exact PEmpty.elim h
    · exact (components_subsingleton (A := A)).elim _ _
    · exact PEmpty.elim g
    · exact PEmpty.elim g
    · exact PEmpty.elim h
    · rfl
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · exact PEmpty.elim g
    · exact PEmpty.elim g
    · exact PEmpty.elim h
    · rfl

/-- Forgetful projection from `HomotopyTotal A` to `ArrowBase`. -/
noncomputable def homotopyProjection : HomotopyTotal A ⥤ ArrowBase where
  obj
    | .source => .pt
    | .target => .target
  map {X Y} f := by
    cases X <;> cases Y
    · exact PUnit.unit
    · exact PUnit.unit
    · exact PEmpty.elim f
    · exact PUnit.unit
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Every morphism in `HomotopyTotal A` over `[η] : * → B(C₂)` fails Mathlib's ordinary
`Functor.IsCartesian` condition: two distinct vertical automorphisms (`AddEquiv.refl A` and
`flip v`) satisfy the same factorization equation. -/
theorem not_isCartesian_homotopyProjection
    (φ : (HomotopyTotal.source : HomotopyTotal A) ⟶ .target) :
    ¬ (homotopyProjection A).IsCartesian baseArrow φ := by
  intro hcart
  obtain ⟨v, -, -⟩ := not_unique_any_class (A := A) φ
  let f₁ : (HomotopyTotal.source : HomotopyTotal A) ⟶ .source := AddEquiv.refl A
  let f₂ : (HomotopyTotal.source : HomotopyTotal A) ⟶ .source := flip v
  have : (homotopyProjection A).IsHomLift (𝟙 ArrowBase.pt) f₁ :=
    IsHomLift.map (homotopyProjection A) f₁
  have : (homotopyProjection A).IsHomLift (𝟙 ArrowBase.pt) f₂ :=
    IsHomLift.map (homotopyProjection A) f₂
  have heq : f₂ ≫ φ = f₁ ≫ φ := (components_subsingleton (A := A)).elim _ _
  have huniq : f₂ = f₁ := Functor.IsCartesian.ext (homotopyProjection A) baseArrow φ f₂ f₁ heq
  exact flip_not_id v huniq

/-- Consequently no morphism over `[η]` is strongly Cartesian either. -/
theorem not_isStronglyCartesian_homotopyProjection
    (φ : (HomotopyTotal.source : HomotopyTotal A) ⟶ .target) :
    ¬ (homotopyProjection A).IsStronglyCartesian baseArrow φ := by
  intro hstrong
  exact not_isCartesian_homotopyProjection A φ inferInstance

/-- The homotopy-class projection `homotopyProjection A` is not prefibered (and hence admits no
Cartesian lift of `baseArrow`). When `Lift A` is empty (e.g. `A = 0`) this holds merely because no
arrow lies over `baseArrow`; the mathematical content is the case where `Lift A` is nonempty. -/
theorem not_isPreFibered_homotopyProjection : ¬ (homotopyProjection A).IsPreFibered := by
  intro hpf
  obtain ⟨b, φ, hcart⟩ :=
    IsPreFibered.exists_isCartesian (homotopyProjection A)
      (a := (HomotopyTotal.target : HomotopyTotal A)) rfl baseArrow
  have hb : (homotopyProjection A).obj b = ArrowBase.pt :=
    @IsHomLift.domain_eq _ _ _ _ (homotopyProjection A) _ _ _ _ baseArrow φ hcart.toIsHomLift
  cases b with
  | source => exact not_isCartesian_homotopyProjection A φ hcart
  | target => cases hb

/-- The homotopy-class projection `homotopyProjection A` is not an ordinary Grothendieck
fibration (with the non-vacuous content being the case where `Lift A` is nonempty). -/
theorem not_isFibered_homotopyProjection : ¬ (homotopyProjection A).IsFibered := by
  intro hf
  exact not_isPreFibered_homotopyProjection A inferInstance

end HomotopyTotalCategory

end HigherToposTheory.SignLocalSystemBands
